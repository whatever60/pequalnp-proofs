module

public import PEqualNP.Research.ParityLabelGraph

/-! # Relocating a parity defect in the bijective pebble game

After a pebble has been lifted, each possible new base site may use a different
path avoiding the occupied sites. Their local translations fit together into
one bijection announced before the new site is known.
-/

public section

namespace ParityLabelGraph
open Finset Function
open scoped Classical
variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (R : Rows V E) (b b' : V → Bit)

def incident (v : V) (e : E) := ∃ p, R.edge v p=e

def Ends (e : E) (v w : V) := v≠w ∧ ∀ u, incident R u e ↔ u=v ∨ u=w

def AwayStep (S : Finset V) (v w : V) := v∉S ∧ w∉S ∧ ∃ e, Ends R e v w

abbrev AwayPath (S : Finset V) := Relation.ReflTransGen (AwayStep R S)

def Defect (A : E → Bit) (w : V) :=
  ∀ u, charge R A u=(b' u-b u)+(if u=w then 1 else 0)

def agrees (A B : E → Bit) (S : Finset V) := ∀ v∈S, ∀ p, B (R.edge v p)=A (R.edge v p)

def flip (A : E → Bit) (e f : E) := A f + (if f=e then 1 else 0 : Bit)

theorem charge_flip (A : E → Bit) (e : E) (u : V) :
    charge R (flip A e) u=charge R A u+(if incident R u e then 1 else 0) := by
  classical
  unfold charge flip
  rw [sum_add_distrib]
  congr 1
  by_cases hit : incident R u e
  · obtain ⟨p,hp⟩ := hit
    have inv (q : Port) : R.edge u q=e ↔ q=p := ⟨fun g => R.distinct u (g.trans hp.symm),fun h => h ▸ hp⟩
    simp [inv,show incident R u e from ⟨p,hp⟩]
  · have miss (q : Port) : R.edge u q≠e := fun h => hit ⟨q,h⟩
    simp [miss,hit]

theorem move_defect {A : E → Bit} {v w : V} (d : Defect R b b' A v) {e : E}
    (ends : Ends R e v w) : Defect R b b' (flip A e) w := by
  intro u
  rw [charge_flip,d,ends.2]
  by_cases uv : u=v
  · have uw : u≠w := fun g => ends.1 (uv.symm.trans g)
    simp [uv,ends.1,add_assoc,CharTwo.add_self_eq_zero]
  · by_cases uw : u=w <;> simp [uv,uw,ends.1.symm]

theorem relocate {A : E → Bit} {v w : V} (S : Finset V) (d : Defect R b b' A v)
    (path : AwayPath R S v w) : ∃ B, Defect R b b' B w ∧ agrees R A B S := by
  induction path with
  | refl => exact ⟨A,d,fun _ _ _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨B,ch,preserve⟩ := ih
    obtain ⟨free,free',e,ends⟩ := step
    refine ⟨flip B e,move_defect R b b' ch ends,?_⟩
    intro u hu p
    have neq : R.edge u p≠e := by
      intro eq
      rcases (ends.2 u).mp ⟨p,eq⟩ with e|e
      · exact free (e ▸ hu)
      · exact free' (e ▸ hu)
    simpa [flip,neq] using preserve u hu p

theorem same_translation {A B : E → Bit} {S : Finset V} (h : agrees R A B S) {v : V} (hv : v∈S) :
    translate R B v=translate R A v := by
  simp [translate,offset,h v hv]

/-- A bijection chosen before the new pebble. For every possible destination
there is a single edge signing which implements the announced bijection at
that destination and at all already occupied sites. -/
theorem announced_bijection (S : Finset V) (A : E → Bit) (w : V) (old : Defect R b b' A w)
    (safe : V → V → Prop)
    (escape : ∀ v, ∃ w', w'∉insert v S ∧ safe v w' ∧ AwayPath R S w w') :
    ∃ F : Equiv.Perm (V × State),
      (∀ u : V × State, (F u).1=u.1) ∧
      (∀ u∈S, ∀ a, F (u,a)=(u,translate R A u a)) ∧
      ∀ v, ∃ B w', Defect R b b' B w' ∧ w'∉insert v S ∧ safe v w' ∧
        (∀ u∈insert v S, ∀ a, F (u,a)=(u,translate R B u a)) ∧
        (∀ u∈insert v S, ∀ z∈insert v S, ∀ a s,
          (graph R b').Adj (F (u,a)) (F (z,s)) ↔ (graph R b).Adj (u,a) (z,s)) := by
  classical
  choose root outside next reach using escape
  choose mask defects preserved using fun v => relocate R b b' S old (reach v)
  let P (v : V) := translate R (mask v) v
  let F : Equiv.Perm (V × State) := {
    toFun := fun u => (u.1,P u.1 u.2)
    invFun := fun u => (u.1,(P u.1).symm u.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }
  have kept (u : V) (hu : u∈S) (a : State) : F (u,a)=(u,translate R A u a) := by
    change (u,translate R (mask u) u a)=_
    rw [same_translation R (preserved u) hu]
  refine ⟨F,fun _ => rfl,kept,fun v => ?_⟩
  have all (u : V) (hu : u∈insert v S) (a : State) : F (u,a)=(u,translate R (mask v) u a) := by
    rcases mem_insert.mp hu with e|inS
    · subst u; rfl
    · rw [kept u inS,same_translation R (preserved v) inS]
  refine ⟨mask v,root v,defects v,outside v,next v,all,?_⟩
  intro u hu z hz a s
  rw [all u hu,all z hz]
  have exactAt (i : V) (hi : i∈insert v S) : charge R (mask v) i=b' i-b i := by
    have ne : i≠root v := fun eq => outside v (eq ▸ hi)
    simpa [ne] using defects v i
  exact translate_adj R b b' _ (exactAt u hu) (exactAt z hz) a s

end ParityLabelGraph
