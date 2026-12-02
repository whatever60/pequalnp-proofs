import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Small witnesses against an almost-spanning clique

Hajnal's clique collection lemma bounds the support of an obstruction to
covering the nonedges by `a` vertices. It suffices to minimize the vertex
set. This is the witness used by Andreev and Jukna's perfect hashing method.
-/

namespace CliqueObstructions
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- No clique on these vertices can omit as few as `a` of them. -/
def Obstructs (G : SimpleGraph V) (a : ℕ) (W : Finset V) : Prop :=
  ∀ K ⊆ W, G.IsClique (K : Set V) → K.card + a + 1 ≤ W.card

/-- Hajnal's union/intersection argument. The two sets represent the
intersection and union of maximum cliques encountered so far. -/
theorem hajnal_count {W : Finset V} {r : ℕ}
    (upper : ∀ K ⊆ W, G.IsClique (K : Set V) → K.card ≤ r)
    (avoids : ∀ x ∈ W, ∃ K ⊆ W, G.IsClique (K : Set V) ∧ K.card = r ∧ x ∉ K)
    (I U : Finset V) (sub : I ⊆ U) (inside : U ⊆ W)
    (cross : ∀ x ∈ I, ∀ y ∈ U, x ≠ y → G.Adj x y) : I.card + U.card ≤ W.card := by
  classical
  induction I using Finset.strongInductionOn generalizing U with
  | _ I ih =>
    by_cases empty : I = ∅
    · simpa [empty] using card_le_card inside
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨K, hKW, hK, hKr, miss⟩ := avoids x (inside (sub hx))
    have narrow : I ∩ K ⊂ I := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
      intro eq
      exact miss (mem_inter.mp (show x ∈ I ∩ K by rw [eq]; exact hx)).2
    have next := ih (I ∩ K) narrow (U ∪ K) (fun y hy => mem_union_left _ (sub (mem_inter.mp hy).1))
      (union_subset inside hKW) (by
        intro y hy z hz ne
        rcases mem_union.mp hz with old | new
        · exact cross y (mem_inter.mp hy).1 z old ne
        · exact hK (mem_inter.mp hy).2 new ne)
    have mixed : G.IsClique ((I ∪ (K ∩ U) : Finset V) : Set V) := by
      intro u hu v hv uv
      rcases mem_union.mp hu with iu | ku <;> rcases mem_union.mp hv with iv | kv
      · exact cross u iu v (sub iv) uv
      · exact cross u iu v (mem_inter.mp kv).2 uv
      · exact (cross v iv u (mem_inter.mp ku).2 uv.symm).symm
      · exact hK (mem_inter.mp ku).1 (mem_inter.mp kv).1 uv
    have bound := upper (I ∪ (K ∩ U)) (union_subset (sub.trans inside) (inter_subset_left.trans hKW)) mixed
    have same : I ∩ (K ∩ U) = I ∩ K := by
      ext y
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, sub h.1⟩⟩
    have mixedCard := card_union_add_card_inter I (K ∩ U)
    rw [same] at mixedCard
    have grow := card_union_add_card_inter U K
    rw [inter_comm U K] at grow
    omega

/-- A vertex-minimal obstruction to deleting `a` vertices has at most
`2(a+1)` vertices. All its nonedges are inherited from the original graph. -/
theorem small_obstruction (G : SimpleGraph V) {a : ℕ} (A : Finset V) (fails : Obstructs G a A) :
    ∃ W ⊆ A, W.card ≤ 2*(a+1) ∧ Obstructs G a W := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases drop : ∃ u ∈ A, Obstructs G a (A.erase u)
    · obtain ⟨u, hu, h⟩ := drop
      obtain ⟨W, sub, small, bad⟩ := ih _ (erase_ssubset hu) h
      exact ⟨W, sub.trans (erase_subset ..), small, bad⟩
    refine ⟨A, Subset.rfl, ?_, fails⟩
    have avoids (x : V) (hx : x ∈ A) : ∃ K ⊆ A, G.IsClique (K : Set V) ∧
        K.card = A.card - (a+1) ∧ x ∉ K := by
      have no : ¬ Obstructs G a (A.erase x) := fun h => drop ⟨x, hx, h⟩
      simp only [Obstructs, not_forall] at no
      obtain ⟨K, sub, clique, tooLarge⟩ := no
      have inA := sub.trans (erase_subset x A)
      have upper := fails K inA clique
      have size := card_erase_add_one hx
      exact ⟨K, inA, clique, by omega, fun h => (mem_erase.mp (sub h)).1 rfl⟩
    have atLeast := fails ∅ (empty_subset _) (by simp)
    simp only [card_empty, zero_add] at atLeast
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨K, sub, clique, size, _⟩ := avoids u hu
    have h := hajnal_count (G := G) (W := A) (r := A.card - (a+1))
      (fun S sub hc => by have := fails S sub hc; omega) avoids K K Subset.rfl sub
      (fun _ h _ h' ne => clique h h' ne)
    omega

end CliqueObstructions
