import PEqualNP.Research.MarkedCliqueCircuits
import PEqualNP.Research.PerfectHashFamily
import PEqualNP.Outside.L_meta_123370

/-!
# An AND/OR circuit for sparse edge-count bands of CLIQUE

A clique vertex must have degree at least `k-1`. Handshaking limits the number of
these eligible vertices on sparse graphs. The marked-clique circuit applies to all
such graphs with the same gates. The inputs use the desk's triangular edge order.
-/

namespace SparseBandCircuits
open Finset SimpleGraph SparseCliqueBand MarkedClique MarkedCliqueCircuits MonotoneConstruction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_1440 (emptyCircuit nextWire value withOutput)
open PEqualNP.Outside.L_meta_123370 (E code_lt code_unique read_ofFn Clique)
variable {X V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] {n : ℕ}

open scoped Classical in
theorem high_card_le {G : SimpleGraph V} {k t : ℕ} (hk : 2 ≤ k)
    (sparse : 2*G.edgeFinset.card ≤ (k+t)*(k-1)) : (high k G).card ≤ k+t := by
  have upper : (high k G).card * (k-1) ≤ 2*G.edgeFinset.card := by
    calc
      _ = ∑ _v ∈ high k G, (k-1) := by simp
      _ ≤ ∑ v ∈ high k G, G.degree v := sum_le_sum (fun _ hv => (mem_filter.mp hv).2)
      _ ≤ ∑ v, G.degree v := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := G.sum_degrees_eq_twice_card_edges
  by_contra! tooMany
  have strict := Nat.mul_lt_mul_of_pos_right tooMany (show 0 < k-1 by omega)
  omega

theorem high_iff_clique (k : ℕ) (G : SimpleGraph V) :
    HasMarkedClique G (high k G) k ↔ hasClique k G := by
  constructor
  · rintro ⟨K, _, size, clique⟩; exact ⟨K, size, clique⟩
  · rintro ⟨K, size, clique⟩; exact ⟨K, clique_high size clique, size, clique⟩

def sparseCost (v q hashes k : ℕ) := v*thresholdCost v (k-1) +
  (hashes*colorTableCost v q k + hashes + 1)

open scoped Classical in
theorem sparse_circuit (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (family : Finset (V → C)) (k t : ℕ) (hk : 2 ≤ k) (perfect : Perfect family (2*(t+1)))
    (edges : ∀ u v, u ≠ v → Wired input B (fun x => (G x).Adj u v)) :
    ∃ D, Ext B D (sparseCost (Fintype.card V) (Fintype.card C) family.card k) ∧
      ∃ i < nextWire n D, ∀ x, 2*(G x).edgeFinset.card ≤ (k+t)*(k-1) →
        (value D (List.ofFn (input x)) i = true ↔ hasClique k (G x)) := by
  classical
  let A x := high k (G x)
  obtain ⟨T, build, hw⟩ := batch input B (univ : Finset V) (fun u x => u ∈ A x)
    (thresholdCost (Fintype.card V) (k-1)) (by
      intro u _ D pre
      let S := (univ : Finset V).erase u
      obtain ⟨E, e, cnt⟩ := threshold input D S (fun v x => (G x).Adj u v) (k-1) (by
        intro v hv
        exact (edges u v (mem_erase.mp hv).1.symm).keep pre)
      refine ⟨E, e.relax (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ S)) _), ?_⟩
      apply (cnt _ le_rfl).congr
      intro x
      have eq : positives S (fun v x => (G x).Adj u v) x = (G x).neighborFinset u := by
        ext v
        simp only [positives, mem_filter, S, mem_erase, mem_univ, and_true, mem_neighborFinset]
        exact ⟨And.right, fun adj => ⟨adj.ne.symm, adj⟩⟩
      rw [eq, card_neighborFinset_eq_degree]
      simp [A, high])
  obtain ⟨D, e, i, before, eval⟩ := marked_circuit input T G A family k t perfect
    (fun u => hw u (mem_univ _)) (fun u v ne => (edges u v ne).keep build.pre)
  refine ⟨D, (build.trans e).relax (by simp [sparseCost]), i, before, fun x sparse => ?_⟩
  exact (eval x (high_card_le hk sparse)).trans (high_iff_clique k (G x))

/-- Edge index of an unordered pair, including a harmless value on the diagonal. -/
def index {v : ℕ} (i j : Fin v) := E (max i.val j.val) + min i.val j.val

theorem index_comm {v : ℕ} (i j : Fin v) : index i j = index j i := by simp [index, max_comm, min_comm]

theorem index_lt {v : ℕ} {i j : Fin v} (ne : i ≠ j) : index i j < E v := by
  rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h) : i.val ≠ j.val) with less | more
  · simpa [index,max_eq_right less.le,min_eq_left less.le] using code_lt less j.isLt
  · simpa [index,max_eq_left more.le,min_eq_right more.le] using code_lt more i.isLt

def bitGraph {v : ℕ} (x : Fin (E v) → Bool) : SimpleGraph (Fin v) where
  Adj i j := i ≠ j ∧ (List.ofFn x).getD (index i j) false = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [index_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem bit_clique {v k : ℕ} (x : Fin (E v) → Bool) : hasClique k (bitGraph x) ↔ Clique k x := by
  rw [hasClique_iff_exact]
  constructor
  · rintro ⟨K, card, complete⟩
    refine ⟨K, card, fun i hi j hj less => ?_⟩
    have edge := complete hi hj (fun h => (ne_of_lt less) (congrArg Fin.val h))
    simpa [index, max_eq_right less.le, min_eq_left less.le] using edge.2
  · rintro ⟨K, card, complete⟩
    refine ⟨K, card, fun i hi j hj ne => ⟨ne, ?_⟩⟩
    rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h) : i.val ≠ j.val) with less | more
    · simpa [index, max_eq_right less.le, min_eq_left less.le] using complete i hi j hj less
    · simpa [index, max_eq_left more.le, min_eq_right more.le] using complete j hj i hi more

open scoped Classical in
theorem official_circuit {v k t : ℕ} (hk : 2 ≤ k) (family : Finset (Fin v → C))
    (perfect : Perfect family (2*(t+1))) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ sparseCost v (Fintype.card C) family.card k ∧
      ∀ x : Fin (E v) → Bool, 2*(bitGraph x).edgeFinset.card ≤ (k+t)*(k-1) →
        (D.eval (List.ofFn x) = true ↔ Clique k x) := by
  classical
  let inp (x : Fin (E v) → Bool) := x
  have edges (u w : Fin v) (ne : u ≠ w) : Wired inp emptyCircuit (fun x => (bitGraph x).Adj u w) := by
    let i : Fin (E v) := ⟨index u w, index_lt ne⟩
    apply (input_wire inp emptyCircuit i).congr
    intro x
    change x i = true ↔ u ≠ w ∧ _
    rw [read_ofFn x (index_lt ne)]
    simp [i, ne]
  obtain ⟨D, ext, i, _, val⟩ := sparse_circuit inp emptyCircuit bitGraph family k t hk perfect edges
  let E' := withOutput D i
  have mono : Monotone2 D := ext.legal (by simp [Monotone2, emptyCircuit])
  refine ⟨E', mono, ?_, fun x sparse => (val x sparse).trans (bit_clique x)⟩
  simpa [E', withOutput, emptyCircuit, Circuit.size] using ext.size


private def symIndex {v : ℕ} : Sym2 (Fin v) → ℕ := Sym2.lift ⟨index, index_comm⟩

private theorem ordered_index {v : ℕ} {i j : Fin v} (less : i.val < j.val) :
    symIndex s(i,j) = E j.val + i.val := by
  simp [symIndex, index, max_eq_right less.le, min_eq_left less.le]

private theorem edge_ordered {v : ℕ} {G : SimpleGraph (Fin v)} (e : Sym2 (Fin v))
    (edge : e ∈ G.edgeSet) : ∃ i j : Fin v, i.val < j.val ∧ e = s(i,j) := by
  induction e using Sym2.ind with
  | _ i j =>
    have adj : G.Adj i j := edge
    have ne : i.val ≠ j.val := fun h => adj.ne (Fin.ext h)
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,rfl⟩
    · exact ⟨j,i,h,Sym2.eq_swap⟩

private theorem triangular_surj {v z : ℕ} (small : z < E v) :
    ∃ i j : Fin v, i.val < j.val ∧ E j.val + i.val = z := by
  induction v with
  | zero => simp [E] at small
  | succ v ih =>
    by_cases prev : z < E v
    · obtain ⟨i,j,lt,eq⟩ := ih prev
      exact ⟨i.castSucc, j.castSucc, lt, eq⟩
    · rw [PEqualNP.Outside.L_meta_123370.E_succ] at small
      exact ⟨⟨z-E v, by omega⟩, ⟨v, by omega⟩, by simp; omega, by simp; omega⟩

open scoped Classical in
theorem edge_weight {v : ℕ} (x : Fin (E v) → Bool) :
    (bitGraph x).edgeFinset.card = (List.ofFn x).count true := by
  classical
  rw [PEqualNP.Outside.L_meta_123370.wt_on]
  have indexSmall {e} (h : e ∈ (bitGraph x).edgeFinset) : symIndex e < E v := by
    obtain ⟨i,j,lt,rfl⟩ := edge_ordered _ (mem_edgeFinset.mp h)
    rw [ordered_index lt]
    exact code_lt lt j.isLt
  let enc (e : Sym2 (Fin v)) (h : e ∈ (bitGraph x).edgeFinset) : Fin (E v) :=
    ⟨symIndex e,indexSmall h⟩
  apply Finset.card_bij enc
  · intro e he
    obtain ⟨i,j,_,rfl⟩ := edge_ordered _ (mem_edgeFinset.mp he)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have edge : (bitGraph x).Adj i j := mem_edgeFinset.mp he
    have adj := edge.2
    rw [read_ofFn x (index_lt edge.1)] at adj
    exact adj
  · intro e he d hd eq
    have codes : symIndex e = symIndex d := congrArg Fin.val eq
    obtain ⟨i,j,less,rfl⟩ := edge_ordered _ (mem_edgeFinset.mp he)
    obtain ⟨i',j',less',rfl⟩ := edge_ordered _ (mem_edgeFinset.mp hd)
    rw [ordered_index less, ordered_index less'] at codes
    obtain ⟨left,right⟩ := code_unique less less' codes
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext left,Fin.ext right⟩)
  · intro z hz
    obtain ⟨i,j,less,eq⟩ := triangular_surj z.isLt
    have idx : index i j = z.val := (ordered_index less).trans eq
    have different : i ≠ j := fun h => (ne_of_lt less) (congrArg Fin.val h)
    have edge : s(i,j) ∈ (bitGraph x).edgeFinset := by
      apply mem_edgeFinset.mpr
      change (bitGraph x).Adj i j
      refine ⟨different, ?_⟩
      rw [idx, read_ofFn x z.isLt]
      exact (mem_filter.mp hz).2
    exact ⟨s(i,j),edge,Fin.ext idx⟩

/-- Unconditional sparse-band circuit in the desk's triangular edge encoding.
The parameter `s` in the size bound is twice the permitted excess of eligible
vertices, plus two. The same circuit serves every weight in the band. -/
theorem sparse_clique_band {v k t : ℕ} (hk : 2 ≤ k) :
    ∃ D : Circuit, Monotone2 D ∧
      D.size ≤ sparseCost v (2*(2*(t+1))) (2^(2*(t+1))*(v+1)) k ∧
      ∀ x : Fin (E v) → Bool, 2*(List.ofFn x).count true ≤ (k+t)*(k-1) →
        (D.eval (List.ofFn x) = true ↔ Clique k x) := by
  obtain ⟨H, perfect, few⟩ := PerfectHashFamily.exists_perfect (Fin v) (2*(t+1)) (by omega)
  obtain ⟨D, mono, size, works⟩ := official_circuit hk H perfect
  simp only [Fintype.card_fin] at few size
  refine ⟨D, mono, size.trans ?_, fun x sparse => works x (by rwa [edge_weight])⟩
  unfold sparseCost
  gcongr

end SparseBandCircuits
