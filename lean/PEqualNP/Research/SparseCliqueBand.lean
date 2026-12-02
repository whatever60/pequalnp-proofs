import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# CLIQUE on bands near its minimum edge count

For OpenGoat L-meta-115538 and L-meta-123075. Two rounds of degree tests
form the base. Each further round guards an endpoint-deletion branch by
the corresponding positive edge bit. A false positive costs at least
`k - 1` more edges per round.
-/

namespace SparseCliqueBand

open Finset SimpleGraph
variable {V : Type*} [Fintype V]

open scoped Classical in
noncomputable def high (k : ℕ) (G : SimpleGraph V) : Finset V :=
  univ.filter fun v => k - 1 ≤ G.degree v

open scoped Classical in
noncomputable def supported (k : ℕ) (G : SimpleGraph V) : Finset V :=
  (high k G).filter fun v => k - 1 ≤ ((G.neighborFinset v) ∩ high k G).card

def hasClique (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, k ≤ S.card ∧ G.IsClique ↑S

omit [Fintype V] in
theorem hasClique_iff_exact (k : ℕ) (G : SimpleGraph V) :
    hasClique k G ↔ ∃ S : Finset V, S.card = k ∧ G.IsClique ↑S := by
  constructor
  · rintro ⟨S, size, complete⟩
    obtain ⟨T, sub, card⟩ := exists_subset_card_eq size
    exact ⟨T, card, complete.subset sub⟩
  · rintro ⟨S, eq, complete⟩
    exact ⟨S, eq.ge, complete⟩

def test (k : ℕ) : ℕ → SimpleGraph V → Prop
  | 0, G => k ≤ (supported k G).card
  | d+1, G => k ≤ (supported k G).card ∧ ∀ u v : V, u ≠ v →
      G.Adj u v ∨ test k d (G.deleteIncidenceSet u) ∨ test k d (G.deleteIncidenceSet v)

open scoped Classical in
theorem high_mono {G H : SimpleGraph V} (le : G ≤ H) (k : ℕ) : high k G ⊆ high k H := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans (degree_le_of_le le)⟩

theorem supported_mono {G H : SimpleGraph V} (le : G ≤ H) (k : ℕ) :
    supported k G ⊆ supported k H := by
  classical
  intro v hv
  obtain ⟨old, deg⟩ := mem_filter.mp hv
  apply mem_filter.mpr
  refine ⟨high_mono le k old, deg.trans (card_le_card ?_)⟩
  intro i hi
  obtain ⟨adj, highi⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr (le ((G.mem_neighborFinset _ _).mp adj)),
    high_mono le k highi⟩

omit [Fintype V] in
theorem cut_mono {G H : SimpleGraph V} (le : G ≤ H) (u : V) :
    G.deleteIncidenceSet u ≤ H.deleteIncidenceSet u := by
  intro x y h
  rw [deleteIncidenceSet_adj] at h ⊢
  exact ⟨le h.1, h.2⟩

theorem test_mono (k d : ℕ) {G H : SimpleGraph V} (le : G ≤ H) : test k d G → test k d H := by
  induction d generalizing G H with
  | zero => exact fun h => h.trans (card_le_card (supported_mono le k))
  | succ d ih =>
    rintro ⟨enough, split⟩
    refine ⟨enough.trans (card_le_card (supported_mono le k)), fun u v ne => ?_⟩
    rcases split u v ne with edge | left | right
    · exact Or.inl (le edge)
    · exact Or.inr (Or.inl (ih (cut_mono le u) left))
    · exact Or.inr (Or.inr (ih (cut_mono le v) right))

open scoped Classical in
theorem clique_high {k : ℕ} {G : SimpleGraph V} {S : Finset V}
    (size : k ≤ S.card) (hc : G.IsClique ↑S) : S ⊆ high k G := by
  intro v hv
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have sub : S.erase v ⊆ G.neighborFinset v := by
    intro u hu
    exact (G.mem_neighborFinset _ _).mpr (hc hv (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm)
  have h := card_le_card sub
  rw [card_erase_of_mem hv, G.card_neighborFinset_eq_degree] at h
  omega

theorem clique_supported {k : ℕ} {G : SimpleGraph V} {S : Finset V}
    (size : k ≤ S.card) (hc : G.IsClique ↑S) : S ⊆ supported k G := by
  classical
  have highs := clique_high size hc
  intro v hv
  apply mem_filter.mpr
  refine ⟨highs hv, ?_⟩
  have sub : S.erase v ⊆ G.neighborFinset v ∩ high k G := by
    intro u hu
    obtain ⟨ne, mem⟩ := mem_erase.mp hu
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hc hv mem ne.symm), highs mem⟩
  have h := card_le_card sub
  rw [card_erase_of_mem hv] at h
  omega

omit [Fintype V] in
theorem clique_survives_cut {G : SimpleGraph V} {S : Finset V} (hc : G.IsClique ↑S)
    {u : V} (outside : u ∉ S) : (G.deleteIncidenceSet u).IsClique ↑S := by
  intro x hx y hy ne
  exact deleteIncidenceSet_adj.mpr ⟨hc hx hy ne, fun eq => outside (eq ▸ hx), fun eq => outside (eq ▸ hy)⟩

theorem complete (k d : ℕ) (G : SimpleGraph V) : hasClique k G → test k d G := by
  induction d generalizing G with
  | zero =>
    rintro ⟨S, sz, hc⟩
    exact sz.trans (card_le_card (clique_supported sz hc))
  | succ d ih =>
    rintro ⟨S, sz, hc⟩
    refine ⟨sz.trans (card_le_card (clique_supported sz hc)), fun u v ne => ?_⟩
    by_cases uS : u ∈ S
    · by_cases vS : v ∈ S
      · exact Or.inl (hc uS vS ne)
      · exact Or.inr (Or.inr (ih _ ⟨S, sz, clique_survives_cut hc vS⟩))
    · exact Or.inr (Or.inl (ih _ ⟨S, sz, clique_survives_cut hc uS⟩))

theorem test_base {k d : ℕ} {G : SimpleGraph V} (h : test k d G) :
    k ≤ (supported k G).card := by cases d with | zero => exact h | succ d => exact h.1

theorem many_high {k : ℕ} {G : SimpleGraph V} (no : ¬ hasClique k G)
    (base : k ≤ (supported k G).card) : k+1 ≤ (high k G).card := by
  classical
  have sub : supported k G ⊆ high k G := Finset.filter_subset _ _
  by_contra small
  have h : (high k G).card = k := by have := card_le_card sub; omega
  have eq : supported k G = high k G := eq_of_subset_of_card_le sub (by omega)
  apply no
  refine ⟨high k G, h.ge, ?_⟩
  intro u hu v hv ne
  have uh : u ∈ high k G := hu
  have us : u ∈ supported k G := eq ▸ uh
  have deg : k-1 ≤ (G.neighborFinset u ∩ high k G).card := (mem_filter.mp us).2
  have nb : G.neighborFinset u ∩ high k G ⊆ (high k G).erase u := by
    intro y hy
    obtain ⟨edge, mem⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp edge).ne.symm, mem⟩
  have allOthers : G.neighborFinset u ∩ high k G = (high k G).erase u := by
    apply eq_of_subset_of_card_le nb
    rw [card_erase_of_mem uh, h]
    exact deg
  have vin : v ∈ (high k G).erase u := mem_erase.mpr ⟨ne.symm, hv⟩
  rw [← allOthers] at vin
  exact (G.mem_neighborFinset _ _).mp (mem_inter.mp vin).1

theorem split_nonedge {k : ℕ} {G : SimpleGraph V} (no : ¬ hasClique k G)
    (base : k ≤ (supported k G).card) :
    ∃ u ∈ high k G, ∃ v ∈ high k G, u ≠ v ∧ ¬ G.Adj u v := by
  classical
  by_contra h
  push Not at h
  apply no
  refine ⟨high k G, (many_high no base).trans' (Nat.le_succ k), ?_⟩
  exact fun u hu v hv ne => h u hu v hv ne

open scoped Classical in
theorem base_edge_floor {k : ℕ} {G : SimpleGraph V} (no : ¬ hasClique k G)
    (base : k ≤ (supported k G).card) :
    (k+1)*(k-1) ≤ 2 * G.edgeFinset.card := by
  calc
    _ ≤ (high k G).card * (k-1) := Nat.mul_le_mul_right _ (many_high no base)
    _ = ∑ _v ∈ high k G, (k-1) := by simp
    _ ≤ ∑ v ∈ high k G, G.degree v := Finset.sum_le_sum (fun _ hv => (mem_filter.mp hv).2)
    _ ≤ ∑ v, G.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := G.sum_degrees_eq_twice_card_edges

open scoped Classical in
theorem false_positive_floor {k d : ℕ} {G : SimpleGraph V} (no : ¬ hasClique k G)
    (h : test k d G) : (k+1)*(k-1) + 2*d*(k-1) ≤ 2 * G.edgeFinset.card := by
  induction d generalizing G with
  | zero => simpa using base_edge_floor no h
  | succ d ih =>
    obtain ⟨u, hu, v, hv, ne, nonedge⟩ := split_nonedge no h.1
    have step (i : V) (hi : i ∈ high k G) (smaller : test k d (G.deleteIncidenceSet i)) :
        (k+1)*(k-1) + 2*(d+1)*(k-1) ≤ 2 * G.edgeFinset.card := by
      have no' : ¬ hasClique k (G.deleteIncidenceSet i) := by
        rintro ⟨S, size, hc⟩
        exact no ⟨S, size, hc.mono (G.deleteIncidenceSet_le i)⟩
      have bound := ih no' smaller
      have drop : (G.deleteIncidenceSet i).edgeFinset.card = G.edgeFinset.card - G.degree i := by
        convert G.card_edgeFinset_deleteIncidenceSet i using 1
      have paid : (k+1)*(k-1) + 2*d*(k-1) ≤ 2*(G.edgeFinset.card - G.degree i) := by
        calc
          _ ≤ 2*(G.deleteIncidenceSet i).edgeFinset.card := by
            convert bound using 1
            congr 4; apply Subsingleton.elim
          _ = _ := congrArg (2 * ·) drop
      have enough : k-1 ≤ G.degree i := (mem_filter.mp hi).2
      have total := G.degree_le_card_edgeFinset i
      have plus : 2*(d+1)*(k-1) = 2*d*(k-1) + 2*(k-1) := by ring
      omega
    rcases h.2 u v ne with edge | left | right
    · exact (nonedge edge).elim
    · exact step u hu left
    · exact step v hv right

open scoped Classical in
theorem exact_on_sparse_graphs {k d : ℕ} {G : SimpleGraph V}
    (sparse : 2 * G.edgeFinset.card < (k+1)*(k-1) + 2*d*(k-1)) :
    test k d G ↔ hasClique k G := by
  refine ⟨fun h => ?_, complete k d G⟩
  by_contra no
  exact (Nat.not_le.mpr sparse) (false_positive_floor no h)

end SparseCliqueBand
