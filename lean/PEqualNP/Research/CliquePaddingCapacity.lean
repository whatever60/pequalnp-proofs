import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic

/-!
# The fixed-edge capacity of a clique-preserving padding

There are `m` original and `t` new vertices. All original edge bits are
retained. The sets `C i` give the original neighbours of each new vertex,
and `H` is the graph on the new vertices. The safety condition forbids a
clique involving a new vertex even when every old edge is present.

This analyzes the padding construction in OpenGoat L-meta-123370. The
maximum is `t*(k-2) + turanNumber t (k-1)` when `m ≥ k-1`.
-/

namespace CliquePaddingCapacity

open Finset SimpleGraph

def Safe {m t : ℕ} (k : ℕ) (C : Fin t → Finset (Fin m)) (H : SimpleGraph (Fin t)) : Prop :=
  ∀ (A : Finset (Fin m)) (B : Finset (Fin t)), B.Nonempty → H.IsClique ↑B →
    (∀ b ∈ B, A ⊆ C b) → A.card + B.card < k

open scoped Classical in
noncomputable def edges {m t : ℕ} (C : Fin t → Finset (Fin m)) (H : SimpleGraph (Fin t)) : ℕ :=
  (∑ u, (C u).card) + H.edgeFinset.card

theorem cross_bound {m t k : ℕ} {C : Fin t → Finset (Fin m)} {H : SimpleGraph (Fin t)}
    (h : Safe k C H) (w : Fin t) : (C w).card ≤ k - 2 := by
  have one := h (C w) {w} (by simp) (by simp) (by simp)
  simp only [card_singleton] at one
  omega

theorem new_clique_free {m t k : ℕ} {C : Fin t → Finset (Fin m)} {H : SimpleGraph (Fin t)}
    (hk : 0 < k) (h : Safe k C H) : H.CliqueFree k := by
  intro B hb
  obtain ⟨clique, card⟩ := H.isNClique_iff.mp hb
  have bound := h ∅ B (card_pos.mp (by omega)) clique (by simp)
  simp [card] at bound

theorem upper {m t k : ℕ} {C : Fin t → Finset (Fin m)} {H : SimpleGraph (Fin t)}
    (hk : 2 ≤ k) (safe : Safe k C H) : edges C H ≤ t*(k-2) + turanNumber t (k-1) := by
  classical
  have cross : (∑ i, (C i).card) ≤ t*(k-2) := by
    simpa using (sum_le_sum (s := univ) (g := fun _ => k-2) (fun i _ => cross_bound safe i))
  have free : H.CliqueFree ((k-1)+1) := by
    rw [show k-1+1=k by omega]
    exact new_clique_free (by omega) safe
  have h := (isTuranMaximal_turanGraph (n := t) (r := k-1) (by omega)).2 free
  exact Nat.add_le_add cross h

def color {r t : ℕ} (hr : 0 < r) (i : Fin t) : Fin r :=
  ⟨i.val % r, Nat.mod_lt _ hr⟩

def oldNeighbors {m t r : ℕ} (hr : 0 < r) (hm : r ≤ m) (i : Fin t) : Finset (Fin m) :=
  (univ.erase (color hr i)).map (Fin.castLEEmb hm)

theorem oldNeighbors_card {m t r : ℕ} (hr : 0 < r) (hm : r ≤ m) (i : Fin t) :
    (oldNeighbors hr hm i).card = r-1 := by simp [oldNeighbors]

theorem construction_safe {m t r : ℕ} (hr : 0 < r) (hm : r ≤ m) :
    Safe (r+1) (oldNeighbors hr hm) (turanGraph t r) := by
  classical
  intro A B nonempty clique cross
  let used := B.image (color hr)
  have count : used.card = B.card := by
    apply Finset.card_image_iff.mpr
    intro i hi j hj eq
    by_contra ne
    exact (turanGraph_adj.mp (clique hi hj ne)) (congrArg Fin.val eq)
  have sub : A ⊆ (univ \ used).map (Fin.castLEEmb hm) := by
    intro x hx
    obtain ⟨i, hi⟩ := nonempty
    obtain ⟨c, _, hc⟩ := mem_map.mp (cross i hi hx)
    refine mem_map.mpr ⟨c, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hc⟩
    rintro mem
    obtain ⟨j, hj, eq⟩ := mem_image.mp mem
    obtain ⟨c', hc', heq⟩ := mem_map.mp (cross j hj hx)
    have unique : c' = c := (Fin.castLEEmb hm).injective (heq.trans hc.symm)
    exact (mem_erase.mp hc').1 (unique.trans eq.symm)
  have ac := card_le_card sub
  rw [card_map, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, count] at ac
  have bc : B.card ≤ r := by
    have := card_le_univ used
    simpa [count] using this
  omega

theorem achievable {m t k : ℕ} (hk : 2 ≤ k) (hm : k-1 ≤ m) :
    ∃ C : Fin t → Finset (Fin m), ∃ H : SimpleGraph (Fin t),
      Safe k C H ∧ edges C H = t*(k-2) + turanNumber t (k-1) := by
  classical
  let r := k-1
  have hr : 0 < r := by dsimp [r]; omega
  refine ⟨oldNeighbors hr hm, turanGraph t r, ?_, ?_⟩
  · convert construction_safe (t := t) hr hm using 1
    dsimp [r]
    omega
  · have sub : r-1 = k-2 := by dsimp [r]; omega
    simp only [edges, oldNeighbors_card, sub, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [turanNumber, r]
    congr 4 <;> apply Subsingleton.elim

end CliquePaddingCapacity
