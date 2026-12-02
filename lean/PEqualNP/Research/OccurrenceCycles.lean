module

public import PEqualNP.Research.SubcubicSatSize

/-! # Constructing the occurrence permutation from an ordinary formula

Each fiber of the literal-to-variable map is put in cyclic order. Doubling
clauses provides at least two occurrences of every variable which appears.
The satisfying assignments in the graph reduction are therefore precisely
the assignments of the original variable names.
-/

public section

namespace SubcubicSatClique
open Finset Function
open scoped Classical
variable {O I A C : Type*}

noncomputable def rotateType (O : Type*) [Fintype O] : Equiv.Perm O :=
  (Fintype.equivFin O).trans ((finRotate (Fintype.card O)).trans (Fintype.equivFin O).symm)

theorem rotateType_ne [Fintype O] (len : 2≤Fintype.card O) (u : O) : rotateType O u≠u := by
  intro e
  have moved : finRotate (Fintype.card O) ((Fintype.equivFin O) u)≠(Fintype.equivFin O) u := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le len]
    exact mem_univ _
  apply moved
  simpa [rotateType] using congrArg (Fintype.equivFin O) e

theorem finRotate_invariant {n : ℕ} (x : Fin n → A) (inv : ∀ j, x (finRotate n j)=x j)
    (a b : Fin n) : x a=x b := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have atZero (j : ℕ) (bound : j<n+1) : x ⟨j,bound⟩=x 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        let i : Fin (n+1) := ⟨j,by omega⟩
        have step : finRotate (n+1) i=⟨j+1,bound⟩ := finRotate_of_lt (by omega)
        rw [←step,inv]
        exact ih (by omega)
    exact (atZero a a.isLt).trans (atZero b b.isLt).symm

theorem rotateType_invariant [Fintype O] (x : O → A) (inv : ∀ o, x (rotateType O o)=x o)
    (u v : O) : x u=x v := by
  let e := Fintype.equivFin O
  have step (j : Fin (Fintype.card O)) : x (e.symm (finRotate _ j))=x (e.symm j) := by
    simpa [rotateType,e] using inv (e.symm j)
  simpa only [Equiv.symm_apply_apply] using finRotate_invariant (fun j => x (e.symm j)) step (e u) (e v)

abbrev Fiber (varOf : O → I) (i : I) := {u : O // varOf u=i}
variable [Fintype O] [DecidableEq I]

noncomputable def occurrenceNext (varOf : O → I) : Equiv.Perm O :=
  (Equiv.sigmaFiberEquiv varOf).symm.trans
    ((Equiv.sigmaCongrRight (fun i => rotateType (Fiber varOf i))).trans (Equiv.sigmaFiberEquiv varOf))

theorem next_fiber (varOf : O → I) (i : I) (u : Fiber varOf i) :
    occurrenceNext varOf u.val=(rotateType (Fiber varOf i) u).val := by
  obtain ⟨p,eq⟩ := u
  subst i
  rfl

theorem next_stays (varOf : O → I) (o : O) : varOf (occurrenceNext varOf o)=varOf o := by
  rw [next_fiber varOf (varOf o) ⟨o,rfl⟩]
  exact (rotateType (Fiber varOf (varOf o)) ⟨o,rfl⟩).2

theorem next_moves (varOf : O → I) (sizes : ∀ o, 2≤Fintype.card (Fiber varOf (varOf o)))
    (o : O) : occurrenceNext varOf o≠o := by
  rw [next_fiber varOf (varOf o) ⟨o,rfl⟩]
  exact fun eq => rotateType_ne (sizes o) ⟨o,rfl⟩ (Subtype.ext eq)

theorem assignment_factors [Nonempty A] (varOf : O → I) (x : O → A)
    (inv : ∀ o, x (occurrenceNext varOf o)=x o) :
    ∃ y : I → A, ∀ o, x o=y (varOf o) := by
  classical
  let y (i : I) : A := if h : Nonempty (Fiber varOf i) then x h.some.val else Classical.arbitrary A
  have same (i : I) (u v : Fiber varOf i) : x u.val=x v.val :=
    rotateType_invariant (fun w : Fiber varOf i => x w.val)
      (fun w => (congrArg x (next_fiber varOf i w)).symm.trans (inv w.val)) u v
  refine ⟨y,fun o => ?_⟩
  have h : Nonempty (Fiber varOf (varOf o)) := ⟨⟨o,rfl⟩⟩
  simpa [y,h] using same (varOf o) ⟨o,rfl⟩ h.some

variable [Fintype C]

def double {B : Type*} (f : Occ C → B) (o : Occ (C × Bool)) : B := f (o.1.1,o.2)

theorem doubled_moves (varOf : Occ C → I) (o : Occ (C×Bool)) :
    occurrenceNext (double varOf) o≠o := by
  apply next_moves
  rintro ⟨⟨c,b⟩,j⟩
  apply Fintype.one_lt_card_iff.mpr
  refine ⟨⟨((c,b),j),rfl⟩,⟨((c,!b),j),rfl⟩,?_⟩
  intro eq
  have impossible := congrArg (fun u => (Subtype.val u).1.2) eq
  cases b <;> cases impossible

theorem doubled_sat_iff (varOf : Occ C → I) (want : Occ C → Bool) :
    Sat (occurrenceNext (double varOf)) (double want) ↔
      ∃ y : I → Bool, ∀ c, ∃ j, y (varOf (c,j))=want (c,j) := by
  constructor
  · rintro ⟨x,inv,all⟩
    obtain ⟨y,eq⟩ := assignment_factors (double varOf) x inv
    refine ⟨y,fun c => ?_⟩
    obtain ⟨j,hit⟩ := all (c,false)
    exact ⟨j,(eq ((c,false),j)).symm.trans hit⟩
  · rintro ⟨y,all⟩
    exact ⟨fun o => y (double varOf o),fun o => congrArg y (next_stays _ o),
      fun ⟨c,_⟩ => all c⟩

end SubcubicSatClique
