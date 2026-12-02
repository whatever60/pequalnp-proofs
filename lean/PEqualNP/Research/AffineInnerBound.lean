import PEqualNP.Research.AffineGraphFrontier
import PEqualNP.Research.InnerAndBound

/-! # An unconditional nesting tradeoff for finite-field incidence circuits -/

namespace AffineGraphFrontier
open PEqualNP MetaComplexity TopForm InnerAndRestriction Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] {n : ℕ} (e : Vertex F ≃ Fin n)

include e in
theorem vertex_count : n = 2*(Fintype.card F)^2 := by
  have size := Fintype.card_congr e
  simpa [Vertex,Pair,pow_two,two_mul] using size.symm

theorem degree_bound (w : Fin n) : (onFin e).degree w ≤ Fintype.card F := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨v,rfl⟩ := e.surjective w
  cases v with
  | inl p =>
    let neighbor (a : F) := e (Sum.inr (a,p.2-a*p.1))
    have inc : (onFin e).neighborFinset (e (.inl p)) ⊆ univ.image neighbor := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨w,rfl⟩ := e.surjective w
      cases w with
      | inl u => simp [onFin,graph] at hw
      | inr l =>
        have adj : p.2=l.1*p.1+l.2 := by simpa [onFin,graph,Incident] using hw
        apply mem_image.mpr
        refine ⟨l.1,mem_univ _,congrArg e (congrArg Sum.inr (Prod.ext rfl ?_))⟩
        change p.2-l.1*p.1=l.2
        linear_combination adj
    exact (card_le_card inc).trans (card_image_le.trans (le_of_eq card_univ))
  | inr l =>
    let neighbor (x : F) := e (Sum.inl (x,l.1*x+l.2))
    have inc : (onFin e).neighborFinset (e (.inr l)) ⊆ univ.image neighbor := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨w,rfl⟩ := e.surjective w
      cases w with
      | inr m => simp [onFin,graph] at hw
      | inl p =>
        have adj : p.2=l.1*p.1+l.2 := by simpa [onFin,graph,Incident] using hw
        exact mem_image.mpr ⟨p.1,mem_univ _,congrArg e (congrArg Sum.inl (Prod.ext rfl adj.symm))⟩
    exact (card_le_card inc).trans (card_image_le.trans (le_of_eq card_univ))

/-- With q² points, q² lines and j internal AND gates, every fan-in-two
monotone circuit of size s for incidence satisfies q³+j ≤ s+j q². -/
theorem affine_inner_tradeoff (C : CircuitLowerBounds.Circuit) (ao : IsAO2 n C)
    (computes : circuitFun n C = NestedCover.graphFun (onFin e) ∅) :
    (Fintype.card F)^3 + (innerAnds n C C.gates.length).card ≤
      C.size + (innerAnds n C C.gates.length).card*(Fintype.card F)^2 := by
  have h := edge_inner_tradeoff (onFin e) C ao computes (noFour e) (Fintype.card F) (degree_bound e)
  rwa [edge_count] at h

/-- In particular, a circuit with at most c q² gates requires at least q-c
inner AND gates. The estimate is unconditional. -/
theorem linear_size_requires_nesting (C : CircuitLowerBounds.Circuit) (ao : IsAO2 n C)
    (computes : circuitFun n C = NestedCover.graphFun (onFin e) ∅) (c : ℕ)
    (small : C.size ≤ c*(Fintype.card F)^2) :
    Fintype.card F ≤ c + (innerAnds n C C.gates.length).card := by
  let q := Fintype.card F
  let j := (innerAnds n C C.gates.length).card
  have positive : 0<q := Fintype.card_pos
  have a : q^3+j ≤ C.size+j*q^2 := affine_inner_tradeoff e C ao computes
  change C.size ≤ c*q^2 at small
  have b : q*q^2 ≤ (c+j)*q^2 := by
    rw [Nat.add_mul]
    have eq : q^3=q*q^2 := by ring
    rw [eq] at a
    omega
  exact (Nat.mul_le_mul_right_iff (Nat.pow_pos positive)).mp b

end AffineGraphFrontier
