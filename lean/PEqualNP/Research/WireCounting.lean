import Mathlib

/-!
# Counting binary merges in a circuit with several output wires

Each wire carries a set of labels. A valid wire can be replaced by earlier valid wires
covering its labels. Replacing an uncharged wire uses at most one predecessor. A charged
wire can use two. This counts distinct gates even when many outputs share a subcircuit.
-/

namespace WireCounting
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def totalLabels (value : ℕ → Finset α) (W : Finset ℕ) := W.biUnion value

theorem merge_count (n t : ℕ) (value : ℕ → Finset α) (valid charge : ℕ → Prop) [DecidablePred charge]
    (leaves : ∀ w<n, valid w → (value w).card ≤ 1)
    (step : ∀ j<t, valid (n+j) → ∃ P : Finset ℕ,
      (∀ w ∈ P, w<n+j ∧ valid w) ∧ value (n+j) ⊆ totalLabels value P ∧
      P.card ≤ 1 + if charge j then 1 else 0)
    (W : Finset ℕ) (outputs : ∀ w ∈ W, w<n+t ∧ valid w) :
    (totalLabels value W).card ≤ W.card + ((range t).filter charge).card := by
  induction t generalizing W with
  | zero =>
    have cap := card_biUnion_le (s:=W) (t:=value)
    have units : ∑ w ∈ W, (value w).card ≤ ∑ _w ∈ W, 1 := by
      apply sum_le_sum
      exact fun w hw => leaves w (by have := (outputs w hw).1; omega) (outputs w hw).2
    simpa [totalLabels] using cap.trans units
  | succ k ih =>
    have less : ∀ j<k, valid (n+j) → ∃ P : Finset ℕ,
        (∀ w ∈ P, w<n+j ∧ valid w) ∧ value (n+j) ⊆ totalLabels value P ∧
        P.card ≤ 1 + if charge j then 1 else 0 := fun j hj => step j (by omega)
    have next : ((range (k+1)).filter charge).card =
        ((range k).filter charge).card + if charge k then 1 else 0 := by
      rw [card_filter,card_filter,sum_range_succ]
    rw [next]
    by_cases used : n+k ∈ W
    swap
    · have old := ih less W (fun w hw => ⟨by
          have top := (outputs w hw).1
          have ne : w≠n+k := fun eq => used (eq ▸ hw)
          omega,(outputs w hw).2⟩)
      omega
    obtain ⟨P,earlier,covers,cost⟩ := step k (by omega) (outputs _ used).2
    let T := W.erase (n+k) ∪ P
    have legal (w : ℕ) (hw : w ∈ T) : w<n+k ∧ valid w := by
      rcases mem_union.mp hw with old | parent
      · obtain ⟨ne,mem⟩ := mem_erase.mp old
        have top := (outputs w mem).1
        exact ⟨by omega,(outputs w mem).2⟩
      · exact earlier w parent
    have covered : totalLabels value W ⊆ totalLabels value T := by
      intro a ha
      obtain ⟨w,mem,yes⟩ := mem_biUnion.mp ha
      by_cases current : w=n+k
      · subst w
        obtain ⟨v,hv,h⟩ := mem_biUnion.mp (covers yes)
        exact mem_biUnion.mpr ⟨v,mem_union_right _ hv,h⟩
      · exact mem_biUnion.mpr ⟨w,mem_union_left _ (mem_erase.mpr ⟨current,mem⟩),yes⟩
    have old := ih less T legal
    have growth : T.card ≤ (W.erase (n+k)).card + P.card := card_union_le _ _
    have lost := card_erase_add_one used
    have incl := card_le_card covered
    omega

end WireCounting
