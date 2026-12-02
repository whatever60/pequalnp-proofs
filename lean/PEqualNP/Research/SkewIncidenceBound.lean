import PEqualNP.Research.IncidenceOrBound
import PEqualNP.Research.IncidenceAndBound

/-!
# Sharp size bounds for incidence circuits with one-sided mixed products

A C4-free relation with E incidences and minimum bipartite vertex cover of size τ
requires at least E−1 OR gates and at least τ mixed AND gates in this class. For a
regular incidence structure with N points and N lines this gives E+N−1 gates.
-/

namespace IncidenceStars
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943 PEqualNP.Outside.L_meta_1943.Base
open PartialNeighborhoods ProjectedGates WeightedCircuit Finset
open scoped Classical

variable {N : ℕ} (I : Fin N → Fin N → Prop) (A : Paths.Network N)

theorem output_mixed (computes : Computes I A) {p l : Fin N} (edge : I p l) : A.mixed A.circuit.output := by
  have on := (computes (one p) (one l)).mpr ⟨p,l,edge,by simp [one],by simp [one]⟩
  constructor
  · by_contra absent
    have dep := E_indep_x N A.circuit A.binary A.back (one l) A.circuit.output (by omega)
      (fun _ => false) (one p)
    obtain ⟨_,_,_,bad,_⟩ := (computes _ _).mp (dep.trans on)
    contradiction
  · by_contra absent
    have dep := E_indep_y N A.circuit A.binary A.back (one p) A.circuit.output (by omega)
      (fun _ => false) (one l)
    obtain ⟨_,_,_,_,bad⟩ := (computes _ _).mp (dep.trans on)
    contradiction

theorem mixed_plus_ors : (mixedAnds A).card+cost 0 A.circuit.gates≤A.circuit.size := by
  let ORs := (range A.circuit.gates.length).filter (fun j => (gateAt A.circuit j).op=GateOp.or)
  have count : ORs.card=cost 0 A.circuit.gates := by
    rw [←price_sum]
    unfold ORs
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    by_cases add : (gateAt A.circuit i).op=GateOp.or <;> simp [price,add]
  have distinct : Disjoint (mixedAnds A) ORs := by
    apply disjoint_left.mpr
    intro j h1 h2
    have mul := (mem_filter.mp h1).2.1
    have add := (mem_filter.mp h2).2
    cases mul.symm.trans add
  have cover : mixedAnds A ∪ ORs ⊆ range A.circuit.gates.length := by
    intro j hj
    rcases mem_union.mp hj with h | h <;> exact (mem_filter.mp h).1
  have cap := card_le_card cover
  rw [card_union_of_disjoint distinct,card_range,count] at cap
  exact cap

theorem edge_plus_cover (computes : Computes I A) (any : ∃ p l, I p l) (four : FourFree I) :
    ∃ P L : Finset (Fin N), (∀ p l, I p l → p∈P ∨ l∈L) ∧
      (edges I).card+(P.card+L.card)≤A.circuit.size+1 := by
  obtain ⟨p,l,edge⟩ := any
  have out := output_mixed I A computes edge
  obtain ⟨P,L,cv,mul⟩ := vertex_cover I A computes out four
  have lo := incidence_or_count I A computes out four
  have hi := mixed_plus_ors A
  exact ⟨P,L,cv,by omega⟩

private def atPoint (p : Fin N) (l : Fin N) := (p,l)
private def atLine (l : Fin N) (p : Fin N) := (p,l)

private theorem count_point_edges (P : Finset (Fin N)) :
    (P.biUnion (fun p => (row I p).image (atPoint p))).card = ∑ p∈P, (row I p).card := by
  rw [card_biUnion]
  · apply sum_congr rfl
    intro p _
    exact card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)
  · intro p _ q _ neq
    apply disjoint_left.mpr
    intro j hp hq
    obtain ⟨_,_,a⟩ := mem_image.mp hp
    obtain ⟨_,_,b⟩ := mem_image.mp hq
    exact neq (congrArg Prod.fst (a.trans b.symm))

private theorem count_line_edges (L : Finset (Fin N)) :
    (L.biUnion (fun l => (col I l).image (atLine l))).card = ∑ l∈L, (col I l).card := by
  rw [card_biUnion]
  · apply sum_congr rfl
    intro l _
    exact card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  · intro a _ b _ neq
    apply disjoint_left.mpr
    intro j ha hb
    obtain ⟨_,_,x⟩ := mem_image.mp ha
    obtain ⟨_,_,y⟩ := mem_image.mp hb
    exact neq (congrArg Prod.snd (x.trans y.symm))

theorem regular_edges (d : ℕ) (points : ∀ p, (row I p).card=d) : (edges I).card=N*d := by
  have eq : edges I=univ.biUnion (fun p => (row I p).image (atPoint p)) := by
    ext e
    rcases e with ⟨p,l⟩
    simp [edges,atPoint,Prod.ext_iff]
  rw [eq,count_point_edges]
  simp [points]

theorem regular_cover (d : ℕ) (positive : 0<d) (rs : ∀ p, (row I p).card=d) (cs : ∀ l, (col I l).card=d)
    {P L : Finset (Fin N)} (cover : ∀ p l, I p l → p∈P ∨ l∈L) : N≤P.card+L.card := by
  let U := P.biUnion (fun p => (row I p).image (atPoint p))
  let V := L.biUnion (fun l => (col I l).image (atLine l))
  have sub : edges I ⊆ U∪V := by
    rintro ⟨p,l⟩ h
    have edge := (mem_filter.mp h).2
    rcases cover p l edge with hp | hl
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨l,(mem_row I).mpr edge,rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨p,(mem_col I).mpr edge,rfl⟩⟩)
  have diff := (card_le_card sub).trans (card_union_le _ _)
  dsimp only [U,V] at diff
  rw [regular_edges I d rs,count_point_edges,count_line_edges] at diff
  simp only [rs,cs,sum_const,smul_eq_mul] at diff
  rw [←Nat.add_mul] at diff
  exact (Nat.mul_le_mul_right_iff positive).mp diff

theorem regular_lower (computes : Computes I A) (any : ∃ p l, I p l) (four : FourFree I)
    (d : ℕ) (positive : 0<d) (points : ∀ p, (row I p).card=d) (lines : ∀ l, (col I l).card=d) :
    N*d+N≤A.circuit.size+1 := by
  obtain ⟨P,L,cv,cost⟩ := edge_plus_cover I A computes any four
  have cover := regular_cover I d positive points lines cv
  rw [regular_edges I d points] at cost
  omega

/-- For the order-three plane this gives precisely the 64-gate target in the
one-sided circuit class. Incidence axioms are degree four and the four-cycle exclusion. -/
theorem order_three (I : Fin 13 → Fin 13 → Prop) (A : Paths.Network 13) (computes : Computes I A)
    (four : FourFree I) (points : ∀ p, (row I p).card=4) (lines : ∀ l, (col I l).card=4) :
    64≤A.circuit.size := by
  have live : (row I 0).Nonempty := card_pos.mp (by rw [points]; decide)
  obtain ⟨l,hl⟩ := live
  have bound := regular_lower I A computes ⟨0,l,(mem_row I).mp hl⟩ four 4 (by decide) points lines
  omega

end IncidenceStars
