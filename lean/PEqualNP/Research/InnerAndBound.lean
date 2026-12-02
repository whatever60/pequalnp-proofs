import PEqualNP.Research.ProductMerges
import PEqualNP.Outside.L_meta_1491

/-!
# An unconditional edge bound with a penalty for inner AND gates

Apply the star counting lemma of L-meta-1491 after the independent-set
restriction. Rewired inner gates are constants or copies, so none of them
receives credit for combining leaves from two branches.
-/

namespace InnerAndRestriction
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open EdgeOwnership CleanedNonEdge Finset
open scoped Classical

namespace Restricted
variable {n : ℕ} (R : Restricted n)

private theorem pair_vertex {j : ℕ} (mul : (R.instr j).op = GateOp.and) (b : Fin 2) {t : Token n}
    (mem : t ∈ R.tokens (opnd R.circuit j b)) (one : t ≠ .one) {u v : Fin n}
    (live : R.meaning (pairInput u v) t = true) :
    ∃ w ∈ R.support (opnd R.circuit j b), w=u ∨ w=v := by
  cases t with
  | one => exact (one rfl).elim
  | vertex w => exact ⟨w,(R.mem_support _ _).mpr mem,by simpa [meaning,pairInput] using live⟩
  | product h => exact (R.operand_plain mul b h mem).elim

private theorem single_witness {j : ℕ} (mul : (R.instr j).op = GateOp.and) (b : Fin 2)
    {t : Token n} (mem : t ∈ R.tokens (opnd R.circuit j b)) (u : Fin n) :
    ∃ w, R.meaning (pairInput w w) t = true := by
  cases t with
  | one => exact ⟨u,rfl⟩
  | vertex w => exact ⟨w,by simp [meaning,pairInput]⟩
  | product h => exact (R.operand_plain mul b h mem).elim

theorem edge_products_on (computes : R.CorrectOnRestriction) {u v : Fin n}
    (edge : (residual R.graph R.anchors).Adj u v) :
    ∃ j ∈ R.outputProducts, ∃ a ∈ R.support (opnd R.circuit j 0),
      ∃ b ∈ R.support (opnd R.circuit j 1), s(u,v) = s(a,b) := by
  let H := residual R.graph R.anchors
  have never (w : Fin n) : ¬ graphFun H ∅ (pairInput w w) = true := fun on =>
    ((pair_graph H w w).mp on).ne rfl
  obtain ⟨t,mem,ev⟩ := (R.output_correct_on computes (pairInput u v)).mpr ((pair_graph _ _ _).mpr edge)
  cases t with
  | one => exact (never u ((R.output_correct_on computes _).mp ⟨.one,mem,rfl⟩)).elim
  | vertex w =>
    exact (never w ((R.output_correct_on computes _).mp ⟨.vertex w,mem,by simp [meaning,pairInput]⟩)).elim
  | product j =>
    have top := (R.mem_output j).mpr mem
    have instr := R.product_instr _ _ mem
    have real := R.survivor instr
    change gateVal n R.circuit j (fixInput R.graph R.anchors (pairInput u v)) = true at ev
    rw [FoldProg.gate_eq R.circuit R.binary j real.1] at ev
    simp only [real.2.2,FoldProg.isA,FoldProg.opv,ite_true,Bool.and_eq_true] at ev
    obtain ⟨l,hl,lv⟩ := (R.correct _ _).mp ev.1
    obtain ⟨r,hr,rv⟩ := (R.correct _ _).mp ev.2
    have ln : l ≠ .one := by
      rintro rfl
      obtain ⟨w,on⟩ := R.single_witness instr 1 hr u
      exact never w (R.forces_product_on computes top hl hr rfl on)
    have rn : r ≠ .one := by
      rintro rfl
      obtain ⟨w,on⟩ := R.single_witness instr 0 hl u
      exact never w (R.forces_product_on computes top hl hr on rfl)
    obtain ⟨a,ah,ab⟩ := R.pair_vertex instr 0 hl ln lv
    obtain ⟨b,bh,bc⟩ := R.pair_vertex instr 1 hr rn rv
    have distinct := (R.cross_adj_on computes top ah bh).ne
    refine ⟨j,top,a,ah,b,bh,?_⟩
    rcases ab with rfl | rfl <;> rcases bc with rfl | rfl
    · exact (distinct rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (distinct rfl).elim

theorem edge_products (computes : circuitFun n R.circuit = graphFun R.graph ∅) {u v : Fin n}
    (edge : (residual R.graph R.anchors).Adj u v) :
    ∃ j ∈ R.outputProducts, ∃ a ∈ R.support (opnd R.circuit j 0),
      ∃ b ∈ R.support (opnd R.circuit j 1), s(u,v) = s(a,b) :=
  R.edge_products_on (R.correct_on_of_global computes) edge

private theorem cross_single {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h4 : NoFourCycle G)
    {A B : Finset (Fin n)} (cross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    A.card ≤ 1 ∨ B.card ≤ 1 := by
  by_cases small : A.card ≤ 1
  · exact Or.inl small
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (by omega : 1<A.card)
    right
    refine (card_le_card ?_).trans (h4 a b ne)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,cross a ha v hv,cross b hb v hv⟩

/-- The restricted graph has at most one edge per available gate, excluding
every inner AND of the original circuit. -/
theorem residual_counts_on (computes : R.CorrectOnRestriction)
    (h4 : NoFourCycle (residual R.graph R.anchors)) :
    ((residual R.graph R.anchors).edgeFinset.card + (innerAnds n R.circuit R.circuit.gates.length).card
      ≤ R.circuit.size) ∧ ∀ K : Finset (Fin n), IsMinCover (residual R.graph R.anchors) K →
      (residual R.graph R.anchors).edgeFinset.card+K.card+(innerAnds n R.circuit R.circuit.gates.length).card
        ≤ R.circuit.size+1 := by
  classical
  let H := residual R.graph R.anchors
  let J := innerAnds n R.circuit R.circuit.gates.length
  have four : NoFourCycle H := h4
  have rect (a b c d : Fin n) (ac : a ≠ c) (bd : b ≠ d) :
      ¬(H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a) := by
    rintro ⟨ab,bc,cd,da⟩
    exact bd (card_le_one.mp (four a c ac) b (mem_filter.mpr ⟨mem_univ _,ab,bc.symm⟩)
      d (mem_filter.mpr ⟨mem_univ _,da.symm,cd⟩))
  have realSum (k : ℕ) (add : (R.instr k).op = GateOp.or) (u : Fin n) :
      u ∈ R.support (n+k) ↔ ∃ v ∈ (R.instr k).inputs, u ∈ R.support v := by
    simp only [R.mem_support]
    exact R.mem_tokens_sum add _
  obtain ⟨⟨Z,hZ,edgeCount⟩,coverCount⟩ := Outside.L_meta_1491.assemble2 n H rect R.instr
    (fun k _ => R.arity k) R.back R.support (fun _ => R.input_support) realSum
    (fun k op => by simp [R.nonsum_support k op]) ∅ (by simp) R.outputProducts (opnd R.circuit)
    (fun j top => ⟨fun _ hu _ hv => R.cross_adj_on computes top hu hv,
      cross_single four (fun _ hu _ hv => R.cross_adj_on computes top hu hv)⟩)
    H.edgeFinset (by
      intro e he
      induction e using Sym2.ind with
      | _ u v => exact R.edge_products_on computes (SimpleGraph.mem_edgeFinset.mp he))
  have zData {k : ℕ} (hk : k ∈ Z) :
      k < R.circuit.gates.length ∧ k ∉ J ∧ (R.instr k).op = GateOp.or := by
    obtain ⟨_,add,⟨a,ha,b,hb,ne,_,_⟩,_⟩ := hZ k hk
    have valid := (R.original_source ha).1
    refine ⟨valid,?_,add⟩
    intro inner
    obtain ⟨_,use,mul⟩ := mem_filter.mp inner
    have small : (R.instr k).inputs.toFinset.card ≤ 1 :=
      (List.toFinset_card_le (l := (R.instr k).inputs)).trans (R.alias_arity valid use mul)
    exact ne (card_le_one.mp small a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb))
  have tData {k : ℕ} (hk : k ∈ R.outputProducts) :
      k < R.circuit.gates.length ∧ k ∉ J ∧ (R.instr k).op = GateOp.and := by
    have mul := R.product_instr _ _ ((R.mem_output _).mp hk)
    have info := R.survivor mul
    exact ⟨info.1,fun hj => info.2.1 (mem_filter.mp hj).2.1,mul⟩
  have tz : Disjoint R.outputProducts Z := disjoint_left.mpr fun k ht hz => by
    have clash := (tData ht).2.2.symm.trans (zData hz).2.2
    cases clash
  have tj : Disjoint (R.outputProducts ∪ Z) J := disjoint_left.mpr fun k hk =>
    (mem_union.mp hk).elim (fun ht => (tData ht).2.1) (fun hz => (zData hz).2.1)
  have sub : (R.outputProducts ∪ Z) ∪ J ⊆ range R.circuit.gates.length := by
    intro k hk
    rcases mem_union.mp hk with first | last
    · rcases mem_union.mp first with t | z
      · exact mem_range.mpr (tData t).1
      · exact mem_range.mpr (zData z).1
    · exact (mem_filter.mp last).1
  have counted := card_le_card sub
  rw [card_union_of_disjoint tj,card_union_of_disjoint tz,card_range] at counted
  refine ⟨(Nat.add_le_add_right edgeCount J.card).trans counted,?_⟩
  intro K minimal
  have cov := coverCount H K (fun _ _ e => SimpleGraph.mem_edgeFinset.mpr e) minimal
  have dz : Disjoint R.productMerges Z := by
    apply disjoint_left.mpr
    intro k mer kz
    obtain ⟨_,_,_,h,top,b,hb,path,_,_⟩ := hZ k kz
    obtain ⟨prod,inProd⟩ := (R.product_merge_data mer).2.2.2
    have token := R.tokens_below path ((mem_filter.mp inProd).2)
    rw [Nat.add_sub_cancel' hb] at token
    have mul := R.product_instr _ _ ((R.mem_output h).mp top)
    exact R.operand_plain mul b prod token
  have df : Disjoint R.productMerges ((R.outputProducts ∪ Z) ∪ J) := by
    apply disjoint_left.mpr
    intro k mer old
    obtain ⟨_,notJ,add,_⟩ := R.product_merge_data mer
    rcases mem_union.mp old with left | right
    · rcases mem_union.mp left with top | raw
      · have clash := (tData top).2.2.symm.trans add
        cases clash
      · exact disjoint_left.mp dz mer raw
    · exact notJ right
  have all : R.productMerges ∪ ((R.outputProducts ∪ Z) ∪ J) ⊆ range R.circuit.gates.length := by
    intro k h
    exact (mem_union.mp h).elim (fun m => mem_range.mpr (R.product_merge_data m).1) (fun h => sub h)
  have budget := card_le_card all
  rw [card_union_of_disjoint df,card_union_of_disjoint tj,card_union_of_disjoint tz,card_range] at budget
  have extra := R.count_product_merges
  change H.edgeFinset.card+K.card+J.card ≤ R.circuit.gates.length+1
  omega

theorem residual_counts (computes : circuitFun n R.circuit = graphFun R.graph ∅)
    (h4 : NoFourCycle R.graph) :
    ((residual R.graph R.anchors).edgeFinset.card + (innerAnds n R.circuit R.circuit.gates.length).card
      ≤ R.circuit.size) ∧ ∀ K : Finset (Fin n), IsMinCover (residual R.graph R.anchors) K →
      (residual R.graph R.anchors).edgeFinset.card+K.card+(innerAnds n R.circuit R.circuit.gates.length).card
        ≤ R.circuit.size+1 :=
  R.residual_counts_on (R.correct_on_of_global computes) (no_four_residual _ _ h4)

theorem residual_bound (computes : circuitFun n R.circuit = graphFun R.graph ∅)
    (h4 : NoFourCycle R.graph) :
    (residual R.graph R.anchors).edgeFinset.card+(innerAnds n R.circuit R.circuit.gates.length).card
      ≤ R.circuit.size := (R.residual_counts computes h4).1

end Restricted

/-- For maximum degree d, even a nonminimal circuit must pay for each edge or
spend an inner AND gate whose graph restriction can erase at most d² edges. -/
theorem edge_inner_tradeoff {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit)
    (ao : IsAO2 n C) (computes : circuitFun n C = graphFun G ∅)
    (four : NoFourCycle G) (d : ℕ) (deg : ∀ v, G.degree v ≤ d) :
    G.edgeFinset.card + (innerAnds n C C.gates.length).card ≤
      C.size + (innerAnds n C C.gates.length).card*d^2 := by
  obtain ⟨I,ind,bound,frozen,_⟩ := restrict_inner G ao
  let R : Restricted n := ⟨G,C,I,ao,ind,frozen⟩
  have budget := R.residual_bound computes four
  have loss := edge_loss G I d deg
  have cost := Nat.mul_le_mul_right (d^2) bound
  change (residual G I).edgeFinset.card + (innerAnds n C C.gates.length).card ≤ C.size at budget
  omega

theorem minimum_cover_exists {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ K, IsMinCover G K := by
  classical
  let P (s : ℕ) := ∃ K : Finset (Fin n), G.IsVertexCover (K : Set (Fin n)) ∧ K.card=s
  have occurs : ∃ s, P s := ⟨_,univ,by simp,rfl⟩
  obtain ⟨K,cov,size⟩ := Nat.find_spec occurs
  refine ⟨K,cov,fun S cS => ?_⟩
  rw [size]
  exact Nat.find_min' occurs (show P S.card from ⟨S,cS,rfl⟩)

/-- For any minimum cover, the full edge-plus-cover bound deteriorates by at most
the loss from the neighborhoods of the independent anchors. -/
theorem edge_cover_inner_tradeoff {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit)
    (ao : IsAO2 n C) (computes : circuitFun n C=graphFun G ∅) (four : NoFourCycle G)
    (d : ℕ) (deg : ∀ v, G.degree v≤d) (K : Finset (Fin n)) (minimal : IsMinCover G K) :
    G.edgeFinset.card+K.card+(innerAnds n C C.gates.length).card ≤
      C.size+1+(innerAnds n C C.gates.length).card*(d^2+d) := by
  obtain ⟨I,ind,cap,frozen,_⟩ := restrict_inner G ao
  let R : Restricted n := ⟨G,C,I,ao,ind,frozen⟩
  let H := residual G I
  obtain ⟨S,minS⟩ := minimum_cover_exists H
  have budget := (R.residual_counts computes four).2 S minS
  change H.edgeFinset.card+S.card+(innerAnds n C C.gates.length).card ≤ C.size+1 at budget
  have edges : G.edgeFinset.card ≤ H.edgeFinset.card+I.card*d^2 := edge_loss G I d deg
  obtain ⟨T,cov,added⟩ := extend_vertex_cover G I S d deg minS.1
  have Kbound := minimal.2 T cov
  have loss := Nat.mul_le_mul_right (d^2+d) cap
  simp only [Nat.mul_add] at loss ⊢
  omega

end InnerAndRestriction
