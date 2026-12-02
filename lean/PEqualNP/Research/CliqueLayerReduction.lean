import PEqualNP.Research.SparseCliqueBand
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# An exact edge layer close to the minimum for CLIQUE

Adjoin a clique of `p` universal vertices to a graph `G`, then put a disjoint
copy of its complement beside it. Each old edge occurs once, in one of the two
components. The resulting edge count depends only on `p` and the old order.
-/

namespace CliqueLayerReduction
open Finset SimpleGraph SparseCliqueBand
variable {A B : Type*}

def universalJoin (A : Type*) (G : SimpleGraph B) : SimpleGraph (A ⊕ B) :=
  ((⊥ : SimpleGraph A) ⊕g Gᶜ)ᶜ

def pad (A : Type*) (G : SimpleGraph B) : SimpleGraph ((A ⊕ B) ⊕ B) := universalJoin A G ⊕g Gᶜ

@[simp] theorem universal_left (G : SimpleGraph B) (i j : A) :
    (universalJoin A G).Adj (.inl i) (.inl j) ↔ i ≠ j := by simp [universalJoin,compl_adj]
@[simp] theorem universal_right (G : SimpleGraph B) (i j : B) :
    (universalJoin A G).Adj (.inr i) (.inr j) ↔ G.Adj i j := by
  simp only [universalJoin,compl_adj,SimpleGraph.sum_adj_inr]
  exact ⟨fun h => by by_contra no; exact h.2 ⟨(fun e => h.1 (congrArg Sum.inr e)),no⟩, fun h => ⟨fun e => h.ne (Sum.inr.inj e),fun bad => bad.2 h⟩⟩
@[simp] theorem universal_cross (G : SimpleGraph B) (i : A) (j : B) :
    (universalJoin A G).Adj (.inl i) (.inr j) := by simp [universalJoin,compl_adj]

open scoped Classical in
theorem disjoint_edges [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B) :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  classical
  have left (a : A) : (G ⊕g H).degree (.inl a) = G.degree a := by
    have same : (G ⊕g H).neighborFinset (.inl a) = (G.neighborFinset a).disjSum (∅ : Finset B) := by
      ext x; cases x <;> simp
    rw [← card_neighborFinset_eq_degree, same, card_disjSum, card_empty, add_zero, card_neighborFinset_eq_degree]
  have right (b : B) : (G ⊕g H).degree (.inr b) = H.degree b := by
    have same : (G ⊕g H).neighborFinset (.inr b) = (∅ : Finset A).disjSum (H.neighborFinset b) := by
      ext x; cases x <;> simp
    rw [← card_neighborFinset_eq_degree, same, card_disjSum, card_empty, zero_add, card_neighborFinset_eq_degree]
  have leftAny (a : A) (instance' : Fintype ((G ⊕g H).neighborSet (.inl a))) :
      @degree _ (G ⊕g H) (.inl a) instance' = G.degree a := by
    convert left a using 1
    congr 1
    apply Subsingleton.elim
  have rightAny (b : B) (instance' : Fintype ((G ⊕g H).neighborSet (.inr b))) :
      @degree _ (G ⊕g H) (.inr b) instance' = H.degree b := by
    convert right b using 1
    congr 1
    apply Subsingleton.elim
  have d := (G ⊕g H).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at d
  simp only [leftAny,rightAny,sum_degrees_eq_twice_card_edges] at d
  omega

private theorem edge_count_irrel (G : SimpleGraph B) (i j : Fintype G.edgeSet) :
    (@edgeFinset B G i).card = (@edgeFinset B G j).card := by
  cases Subsingleton.elim i j
  rfl

open scoped Classical in
theorem exact_layer [Fintype A] [Fintype B] (G : SimpleGraph B) :
    (pad A G).edgeFinset.card = (Fintype.card A + Fintype.card B).choose 2 := by
  classical
  let H := (⊥ : SimpleGraph A) ⊕g Gᶜ
  have emp : H.edgeFinset.card = Gᶜ.edgeFinset.card := by
    rw [show H = _ from rfl, disjoint_edges]
    have ec : (⊥ : SimpleGraph A).edgeFinset = ∅ := by
      ext e
      simp only [mem_edgeFinset, notMem_empty, iff_false]
      simp
    have ecAny (i : Fintype (⊥ : SimpleGraph A).edgeSet) :
        @edgeFinset A ⊥ i = ∅ := by convert ec using 1; congr 1; apply Subsingleton.elim
    simp only [ecAny,card_empty,zero_add]
    exact edge_count_irrel _ _ _
  have disj : Disjoint Hᶜ.edgeFinset H.edgeFinset := disjoint_edgeFinset.mpr disjoint_compl_left
  have eq := card_union_of_disjoint disj
  have total : Hᶜ.edgeFinset ∪ H.edgeFinset = (⊤ : SimpleGraph (A ⊕ B)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_union,mem_edgeFinset,SimpleGraph.mem_edgeSet,compl_adj,top_adj]
      by_cases adj : H.Adj i j
      · simp [adj,adj.ne]
      · simp [adj]
  rw [total,card_edgeFinset_top_eq_card_choose_two,Fintype.card_sum,emp] at eq
  refine (disjoint_edges (universalJoin A G) Gᶜ).trans (?_ : _ = _)
  refine Eq.trans (congrArg₂ (· + ·) (edge_count_irrel (universalJoin A G) _ _) (edge_count_irrel Gᶜ _ _)) eq.symm

private theorem one_side {G : SimpleGraph A} {H : SimpleGraph B}
    {K : Finset (A ⊕ B)} (wc : (G ⊕g H).IsClique (K : Set (A ⊕ B))) :
    K.toRight = ∅ ∨ K.toLeft = ∅ := by
  classical
  by_contra bad
  push Not at bad
  obtain ⟨u,hu⟩ := bad.2
  obtain ⟨v,hv⟩ := bad.1
  simpa using wc (mem_toLeft.mp hu) (mem_toRight.mp hv) (by simp)

/-- The complementary component has only `n` vertices. A larger requested clique
must be in the join and may use at most `p` universal vertices. -/
theorem clique_iff [Fintype A] [Fintype B] (G : SimpleGraph B) (r : ℕ)
    (large : Fintype.card B < Fintype.card A + r) :
    hasClique (Fintype.card A + r) (pad A G) ↔ hasClique r G := by
  classical
  constructor
  · rintro ⟨K,sz,cl⟩
    have side := one_side (G := universalJoin A G) (H := Gᶜ) cl
    have part := K.card_toLeft_add_card_toRight
    have rightcap := card_le_univ K.toRight
    have nil : K.toRight = ∅ := by
      rcases side with good | bad
      · exact good
      · rw [bad,card_empty] at part; omega
    rw [nil,card_empty,add_zero] at part
    have leftparts := K.toLeft.card_toLeft_add_card_toRight
    have leftcap := card_le_univ K.toLeft.toLeft
    refine ⟨K.toLeft.toRight,by omega,?_⟩
    intro u hu v hv ne
    apply (universal_right (A := A) G u v).mp
    exact cl (mem_toLeft.mp (mem_toRight.mp hu)) (mem_toLeft.mp (mem_toRight.mp hv))
      (by simpa using ne)
  · rintro ⟨S,sz,cl⟩
    let U : Finset (A ⊕ B) := (univ : Finset A).disjSum S
    have hc : (universalJoin A G).IsClique (U : Set (A ⊕ B)) := by
      intro x hx y hy ne
      cases x with
      | inl i =>
        cases y with
        | inl j => exact (universal_left G i j).mpr (by simpa using ne)
        | inr j => exact universal_cross G i j
      | inr i =>
        cases y with
        | inl j => exact (universal_cross G j i).symm
        | inr j => exact (universal_right G i j).mpr (cl (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy)
            (by simpa using ne))
    refine ⟨U.map Function.Embedding.inl,by simpa [U] using Nat.add_le_add_left sz (Fintype.card A),?_⟩
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hc hu hv (fun eq => ne (eq ▸ rfl))

/-- Exact surplus, with both sides doubled to keep the statement integral. -/
theorem surplus {p n r : ℕ} (rn : r ≤ n) :
    2*((p+n).choose 2 - (p+r).choose 2) = (n-r)*(2*p+n+r-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le rn
  have twice (z : ℕ) : 2*z.choose 2 = z*(z-1) := by
    rw [Nat.choose_two_right]
    have dv : 2 ∣ z*(z-1) := by
      cases z with
      | zero => simp
      | succ u => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self u).two_dvd
    exact Nat.mul_div_cancel' dv
  rw [Nat.mul_sub,twice,twice]
  by_cases z : p+r = 0
  · have pz : p=0 := by omega
    have rz : r=0 := by omega
    simp [pz,rz]
  · obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero z
    have e : p+(r+d) = u+1+d := by omega
    have f : 2*p+(r+d)+r-1 = 2*u+d+1 := by omega
    rw [e,hu,f]
    simp only [Nat.add_sub_cancel_left]
    rw [show u+1+d-1=u+d by omega]
    have eq : (u+1+d)*(u+d) = (u+1)*u + d*(2*u+d+1) := by ring
    rw [Nat.succ_sub_one,eq,Nat.add_sub_cancel_left]

end CliqueLayerReduction
