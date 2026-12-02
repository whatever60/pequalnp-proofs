import PEqualNP.Research.InnerAndRestriction
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # The surviving graph after fixing independent anchors -/

namespace InnerAndRestriction
open Finset PEqualNP MetaComplexity MetaComplexity.NestedCover TopForm
open scoped Classical
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def Free (I : Finset V) (w : V) : Prop := w ∉ I ∧ ∀ a ∈ I, ¬G.Adj a w

noncomputable def fixInput (I : Finset V) (x : Input V) (w : V) : Bool :=
  if w ∈ I then true else if Free G I w then x w else false

def residual (I : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ Free G I u ∧ Free G I v
  symm := ⟨fun _ _ ⟨e,u,v⟩ => ⟨e.symm,v,u⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem fix_compatible (I : Finset V) (ind : Independent G I) (x : Input V) :
    Compatible G I (fixInput G I x) := by
  refine ⟨fun a ha => by simp [fixInput,ha],?_⟩
  intro a ha v adj
  have outside : v ∉ I := fun hv => ind _ ha _ hv adj
  have blocked : ¬Free G I v := fun hf => hf.2 _ ha adj
  simp [fixInput,outside,blocked]

theorem fixed_true (I : Finset V) (x : Input V) (u : V) :
    fixInput G I x u = true ↔ u ∈ I ∨ Free G I u ∧ x u = true := by
  by_cases inside : u ∈ I <;> by_cases free : Free G I u <;> simp [fixInput,inside,free]

theorem edge_loss [Fintype V] (I : Finset V) (d : ℕ) (deg : ∀ v, G.degree v ≤ d) :
    G.edgeFinset.card ≤ (residual G I).edgeFinset.card + I.card*d^2 := by
  classical
  let N := I.biUnion (fun a => G.neighborFinset a)
  have memN (u : V) : u ∈ N ↔ ∃ a ∈ I, G.Adj a u := by simp [N]
  have outside (u : V) (_hu : u ∉ N) : ∀ a ∈ I, ¬G.Adj a u :=
    fun a ha e => _hu ((memN u).mpr ⟨a,ha,e⟩)
  have cover : G.edgeFinset ⊆ (residual G I).edgeFinset ∪ N.biUnion (fun a => G.incidenceFinset a) := by
    intro edge he
    induction edge using Sym2.ind with
    | _ u v =>
      have uv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      by_cases un : u ∈ N
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u,un,SimpleGraph.mem_incidenceFinset.mpr
          ((G.mk'_mem_incidenceSet_left_iff).mpr uv)⟩)
      by_cases vn : v ∈ N
      · exact mem_union_right _ (mem_biUnion.mpr ⟨v,vn,SimpleGraph.mem_incidenceFinset.mpr
          ((G.mk'_mem_incidenceSet_right_iff).mpr uv)⟩)
      refine mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr ?_)
      exact ⟨uv,⟨fun uin => vn ((memN v).mpr ⟨u,uin,uv⟩),outside u un⟩,
        ⟨fun vin => un ((memN u).mpr ⟨v,vin,uv.symm⟩),outside v vn⟩⟩
  have neighbors : N.card ≤ I.card*d := calc
    _ ≤ ∑ a ∈ I, (G.neighborFinset a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ I, d := sum_le_sum fun a _ => by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using deg a
    _ = _ := by simp
  have lost : (N.biUnion (fun a => G.incidenceFinset a)).card ≤ N.card*d := calc
    _ ≤ ∑ a ∈ N, (G.incidenceFinset a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ N, d := sum_le_sum fun a _ => by simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using deg a
    _ = _ := by simp
  have total := (card_le_card cover).trans (card_union_le _ _)
  calc
    _ ≤ (residual G I).edgeFinset.card + N.card*d := total.trans (Nat.add_le_add_left lost _)
    _ ≤ _ := Nat.add_le_add_left (by simpa [pow_two,Nat.mul_assoc] using Nat.mul_le_mul_right d neighbors) _

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

/-- On the restricted subcube the old graph computes exactly the edge function
of the induced remainder, with the deleted vertices kept as isolates. -/
theorem fixes_graph (I : Finset (Fin n)) (ind : Independent H I) (x : Input (Fin n)) :
    graphFun H ∅ (fixInput H I x) = graphFun (residual H I) ∅ x := by
  apply Bool.eq_iff_iff.mpr
  rw [FoldProg.graphFun_empty,FoldProg.graphFun_empty]
  constructor
  · rintro ⟨u,v,edge,hu,hv⟩
    have fixed := fix_compatible H I ind x
    obtain ⟨fu,xu⟩ := ((fixed_true H I x u).mp hu).resolve_left
      (fun ui => Bool.noConfusion (hv.symm.trans (fixed.2 u ui v edge)))
    obtain ⟨fv,xv⟩ := ((fixed_true H I x v).mp hv).resolve_left
      (fun vi => Bool.noConfusion (hu.symm.trans (fixed.2 v vi u edge.symm)))
    exact ⟨u,v,⟨edge,fu,fv⟩,xu,xv⟩
  · rintro ⟨u,v,⟨edge,fu,fv⟩,xu,xv⟩
    exact ⟨u,v,edge,(fixed_true H I x u).mpr (Or.inr ⟨fu,xu⟩),
      (fixed_true H I x v).mpr (Or.inr ⟨fv,xv⟩)⟩

/-- Add only neighbors of anchors to extend a residual cover to the full graph. -/
theorem extend_vertex_cover (I K : Finset (Fin n)) (d : ℕ) (deg : ∀ v, H.degree v≤d)
    (cover : (residual H I).IsVertexCover (K : Set (Fin n))) :
    ∃ T : Finset (Fin n), H.IsVertexCover (T : Set (Fin n)) ∧ T.card ≤ K.card+I.card*d := by
  classical
  let N := I.biUnion (fun a => H.neighborFinset a)
  have memN (v : Fin n) : v∈N ↔ ∃ a∈I, H.Adj a v := by simp [N]
  have size : N.card ≤ I.card*d := calc
    N.card ≤ ∑ a∈I, (H.neighborFinset a).card := card_biUnion_le
    _ ≤ ∑ _a∈I, d := sum_le_sum fun a _ => by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using deg a
    _ = _ := by simp
  refine ⟨K∪N,?_,(card_union_le _ _).trans (Nat.add_le_add_left size _)⟩
  intro u v adj
  by_cases un : u∈N
  · exact Or.inl (mem_union_right _ un)
  by_cases vn : v∈N
  · exact Or.inr (mem_union_right _ vn)
  have fact : (residual H I).Adj u v := ⟨adj,
    ⟨fun ui => vn ((memN v).mpr ⟨u,ui,adj⟩),fun a ai av => un ((memN u).mpr ⟨a,ai,av⟩)⟩,
    ⟨fun vi => un ((memN u).mpr ⟨v,vi,adj.symm⟩),fun a ai av => vn ((memN v).mpr ⟨a,ai,av⟩)⟩⟩
  exact (cover fact).elim (fun uK => Or.inl (mem_union_left _ uK)) (fun vK => Or.inr (mem_union_left _ vK))

theorem no_four_residual (I : Finset (Fin n)) (h4 : NoFourCycle H) : NoFourCycle (residual H I) := by
  intro a b ne
  refine le_trans (card_le_card ?_) (h4 a b ne)
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2.1.1,(mem_filter.mp hc).2.2.1⟩

end InnerAndRestriction
