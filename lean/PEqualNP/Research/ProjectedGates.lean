import PEqualNP.Research.PartialNeighborhoods
import PEqualNP.Research.GateCost

/-! # Applying partial-neighborhood counting to a projected binary circuit -/

namespace ProjectedGates
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943.Base
open PartialNeighborhoods Finset WeightedCircuit
open scoped Classical

variable {m n : ℕ}

def loadVars (σ : Fin m → Option (Fin n)) (x : Fin n → Bool) (i : Fin m) :=
  ((σ i).map x).getD false

@[simp] theorem load_id (x : Fin n → Bool) : loadVars (fun j => some j) x=x := by
  funext i
  rfl

abbrev lineVars (N : ℕ) : Fin (N+N) → Option (Fin N) := Fin.append (fun _ => none) some

@[simp] theorem load_lines (x : Fin n → Bool) :
    loadVars (lineVars n) x=Fin.append (fun _ => false) x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [loadVars,lineVars,Fin.append_left,Option.map_none,Option.getD_none]
  · simp only [loadVars,lineVars,Fin.append_right,Option.map_some,Option.getD_some]

abbrev read (C : Circuit) (σ : Fin m → Option (Fin n)) (x : Fin n → Bool) (w : ℕ) :=
  VV C (List.ofFn (loadVars σ x)) w

theorem source (C : Circuit) (σ : Fin m → Option (Fin n)) (x : Fin n → Bool) (w : ℕ) (hw : w < m) :
    read C σ x w=loadVars σ x ⟨w,hw⟩ := by
  rw [read,VV_in C _ _ (by simpa using hw),ofFn_getD,difp hw]

noncomputable def program (C : Circuit) (hg : ∀ g∈C.gates, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length=2)
    (hr : ReadsBack m C) (σ : Fin m → Option (Fin n)) : Program (Fin n) where
  inputs := m
  gates := C.gates.length
  left := fun j => (gateAt C j).inputs.getD 0 0
  right := fun j => (gateAt C j).inputs.getD 1 0
  isOr := fun j => decide ((gateAt C j).op=GateOp.or)
  read := read C σ
  earlier := by
    intro j hj
    obtain ⟨a,b,mul | add⟩ := gate_shape C hg j hj
    · simpa [mul] using And.intro (hr j hj a (by simp [mul])) (hr j hj b (by simp [mul]))
    · simpa [add] using And.intro (hr j hj a (by simp [add])) (hr j hj b (by simp [add]))
  step := by
    intro j hj x
    obtain ⟨a,b,mul | add⟩ := gate_shape C hg j hj
    · simpa [mul] using V_and m C hr (List.ofFn (loadVars σ x)) (by simp) j hj a b mul
    · simpa [add] using V_or m C hr (List.ofFn (loadVars σ x)) (by simp) j hj a b add
  mono := by
    intro x y xy w
    apply mono C.gates (List.ofFn (loadVars σ x)) (List.ofFn (loadVars σ y)) (by simp) (fun g gC => (hg g gC).1) _ w
    intro i on
    rw [ofFn_getD] at on ⊢
    by_cases v : i < m
    · rw [difp v] at on ⊢
      cases tag : σ ⟨i,v⟩ with
      | none => simp [loadVars,tag] at on
      | some a =>
        have up := xy a
        simp only [loadVars,tag,Option.map_some,Option.getD_some] at on ⊢
        rw [on] at up
        cases h : y a with
        | true => rfl
        | false => exact ((by decide : ¬(true ≤ false)) (h ▸ up)).elim
    · simp [v] at on
  atomic := by
    intro w hw
    apply card_le_one.mpr
    intro a ha b hb
    have aa := (mem_filter.mp ha).2
    have bb := (mem_filter.mp hb).2
    rw [source C σ _ _ hw] at aa bb
    cases tag : σ ⟨w,hw⟩ with
    | none => simp [loadVars,tag] at aa
    | some i =>
      simp [loadVars,tag,one] at aa bb
      exact aa.symm.trans bb

theorem price_sum (d : ℕ) (C : Circuit) :
    (∑ j∈range C.gates.length, price d (gateAt C j).op) = cost d C.gates := by
  suffices all : ∀ (gs : List Gate) (fallback : Gate),
      (∑ j∈range gs.length, price d (gs.getD j fallback).op) = cost d gs by
    exact all _ _
  intro gs
  induction gs with
  | nil => intro; simp [cost]
  | cons g gs ih =>
    intro fallback
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih]
    change cost d gs + price d g.op=price d g.op+cost d gs
    omega

theorem or_count (C : Circuit) (hg : ∀ g∈C.gates, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length=2)
    (hr : ReadsBack m C) (σ : Fin m → Option (Fin n)) :
    ((program C hg hr σ).orGates (fun _ => True)).card = cost 0 C.gates := by
  rw [← price_sum 0 C]
  unfold Program.orGates
  rw [card_filter]
  apply sum_congr rfl
  intro j _
  by_cases yes : (gateAt C j).op=GateOp.or <;> simp [program,price,yes]

end ProjectedGates
