import PEqualNP.Outside.L_lib_1473
import Mathlib.Tactic

/-!
# Negation cost of preserving input bits in an edge-count band

The Markov grade from OpenGoat's existing circuit library takes fewer than `2^r`
values on an `r`-NOT circuit. At equal grade all wires are ordered along a chain.
A systematic encoding has an output dedicated to each original input. Thus its
weight strictly increases on each portion of the chain of constant grade.
-/

namespace SystematicPadding
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Outside.L_lib_1473_aux.Build1470 (grade grade_bound grade_order)

/-- The input containing precisely its first `j` ones. -/
def firstBits {m : ℕ} (j : ℕ) (i : Fin m) := decide (i.val < j)

def read {m : ℕ} (C : Circuit) (x : Fin m → Bool) (t : ℕ) :=
  (C.wires (List.ofFn x ++ [false,true])).getD t false

def ones {m q : ℕ} (C : Circuit) (tap : Fin q → ℕ) (x : Fin m → Bool) : Finset (Fin q) :=
  univ.filter fun i => read C x (tap i) = true

theorem ordered {m a b : ℕ} (ab : a ≤ b) : @firstBits m a ≤ firstBits b := by
  intro i
  by_cases h : i.val < a
  · simp [firstBits,h,show i.val < b by omega]
  · simp [firstBits,h]

/-- The lower bound even allows two complimentary constant input wires. Taps may repeat. -/
theorem negations_times_width {m q a w : ℕ} (C : Circuit) (legal : FanInTwo C)
    (tap : Fin q → ℕ) (copy : Fin m → Fin q)
    (faithful : ∀ x i, read C x (tap (copy i)) = x i)
    (band : ∀ x : Fin m → Bool, a ≤ (ones C tap x).card ∧ (ones C tap x).card ≤ a+w) :
    m+1 ≤ 2^(notCount C)*(w+1) := by
  let bits (j : Fin (m+1)) := @firstBits m j.val
  let encode (j : Fin (m+1)) : Fin (2^(notCount C)) × Fin (w+1) :=
    (⟨grade C (bits j), grade_bound C _⟩,
     ⟨(ones C tap (bits j)).card - a, by have := band (bits j); omega⟩)
  have strict (i j : Fin (m+1)) (ij : i.val < j.val) (same : grade C (bits i) = grade C (bits j)) :
      (ones C tap (bits i)).card < (ones C tap (bits j)).card := by
    have mono := (grade_order legal (ordered (m := m) ij.le)).2 same
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro c hc
      apply mem_filter.mpr
      have on := (mem_filter.mp hc).2
      have le := mono (tap c)
      change read C (bits i) (tap c) ≤ read C (bits j) (tap c) at le
      rw [on] at le
      refine ⟨mem_univ _, ?_⟩
      cases hv : read C (bits j) (tap c) with
      | true => rfl
      | false => exact ((by decide : ¬ (true ≤ false)) (hv ▸ le)).elim
    · intro eq
      let new : Fin m := ⟨i.val, by have := j.isLt; omega⟩
      have added : copy new ∈ ones C tap (bits j) := by simp [ones, faithful, bits, firstBits, new, ij]
      have absent : copy new ∉ ones C tap (bits i) := by simp [ones, faithful, bits, firstBits, new]
      exact absent (eq ▸ added)
  have unique : Function.Injective encode := by
    intro i j eq
    have gradeEq : grade C (bits i) = grade C (bits j) := congrArg (fun z => z.1.val) eq
    have offsetEq : (ones C tap (bits i)).card-a = (ones C tap (bits j)).card-a :=
      congrArg (fun z => z.2.val) eq
    have bi := band (bits i)
    have bj := band (bits j)
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with ij | e | ji
    · have := strict i j ij gradeEq; omega
    · exact e
    · have := strict j i ji gradeEq.symm; omega
  simpa using Fintype.card_le_of_injective encode unique

/-- At input weight `j`, fill a separate harmless part of the graph with this many edges. -/
def padCount (m w j : ℕ) := (w+1)*(m/(w+1)-j/(w+1))

theorem balanced_weight {m w j : ℕ} (le : j ≤ m) :
    j + padCount m w j = (w+1)*(m/(w+1)) + j%(w+1) := by
  have order : j/(w+1) ≤ m/(w+1) := Nat.div_le_div_right le
  have sum : (w+1)*(j/(w+1)) + (w+1)*(m/(w+1)-j/(w+1)) = (w+1)*(m/(w+1)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have decomp := Nat.mod_add_div j (w+1)
  dsimp [padCount]; omega

theorem balance_band {m w j : ℕ} (le : j ≤ m) :
    (w+1)*(m/(w+1)) ≤ j+padCount m w j ∧ j+padCount m w j ≤ (w+1)*(m/(w+1))+w := by
  rw [balanced_weight le]
  have hm : j % (w+1) < w+1 := Nat.mod_lt _ (by omega)
  omega

end SystematicPadding
