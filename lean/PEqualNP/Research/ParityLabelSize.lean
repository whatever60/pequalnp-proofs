module

public import PEqualNP.Research.ParityLabelGraph

/-! # Exact size of the cubic local parity graph

Three different neighbors each forbid two local states. The other three
states at the same site are also forbidden. This gives nine conflicts and
eighteen undirected conflict edges per base vertex.
-/

public section

namespace ParityLabelGraph
open Finset SimpleGraph
open scoped Classical
variable {V E : Type*} [Fintype V] (R : Rows V E) (b : V → Bit)

/-- For a simple cubic graph each port has one reverse port at its unique
neighbor and the three neighbors are different. -/
structure Links (R : Rows V E) where
  nbr : V → Port → V
  back : V → Port → Port
  noLoop : ∀ v i, nbr v i≠v
  uniqueNbr : ∀ v, Function.Injective (nbr v)
  equalEdge : ∀ v i, R.edge v i=R.edge (nbr v i) (back v i)
  uniqueOther : ∀ v i w j, v≠w → R.edge v i=R.edge w j → w=nbr v i ∧ j=back v i

variable (L : Links R)

noncomputable def forbidden (v : V) (a : State) (i : Port) : Finset (V × State) :=
  {L.nbr v i} ×ˢ univ.filter (fun z : State =>
    read (b (L.nbr v i)) z (L.back v i)≠read (b v) a i)

theorem forbidden_mem {v w : V} (a z : State) (i : Port) :
    (w,z)∈forbidden R b L v a i ↔ w=L.nbr v i ∧
      read (b (L.nbr v i)) z (L.back v i)≠read (b v) a i  := by
  simp only [forbidden,mem_product,mem_singleton,mem_filter,mem_univ,true_and]

theorem forbidden_card (v : V) (a : State) (i : Port) : (forbidden R b L v a i).card=2 := by
  simp [forbidden,card_product,two_states]

theorem neighbors (v : V) (a : State) :
    (graph R b).neighborFinset (v,a)=({v} ×ˢ univ.erase a)∪univ.biUnion (forbidden R b L v a) := by
  classical
  ext ⟨w,z⟩
  rw [mem_neighborFinset,mem_union,mem_product,mem_singleton,mem_erase,mem_biUnion]
  by_cases same : v=w
  · subst w
    rw [graph_same]
    have impossible : ¬∃ i∈univ, (v,z)∈forbidden R b L v a i := by
      rintro ⟨i,_,h⟩
      exact L.noLoop v i ((forbidden_mem R b L a z i).mp h).1.symm
    rw [or_iff_left impossible]
    simp [ne_comm]
  · rw [graph_diff R b same]
    simp only [Ne.symm same,false_and,false_or,mem_univ,true_and]
    constructor
    · rintro ⟨i,j,e,d⟩
      obtain ⟨ew,ej⟩ := L.uniqueOther v i w j same e
      subst w; subst j
      exact ⟨i,(forbidden_mem R b L a z i).mpr ⟨rfl,d.symm⟩⟩
    · rintro ⟨i,h⟩
      obtain ⟨ew,bad⟩ := (forbidden_mem R b L a z i).mp h
      subst w
      exact ⟨i,L.back v i,L.equalEdge ..,bad.symm⟩

include L in
theorem nine (v : V) (a : State) : (graph R b).degree (v,a)=9 := by
  classical
  have parts : ((univ : Finset Port) : Set Port).PairwiseDisjoint (forbidden R b L v a) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨w,z⟩ h g
    exact ne (L.uniqueNbr v (((forbidden_mem R b L a z i).mp h).1.symm.trans
      ((forbidden_mem R b L a z j).mp g).1))
  have elsewhere : Disjoint (({v} : Finset V) ×ˢ univ.erase a) (univ.biUnion (forbidden R b L v a)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨w,z⟩ h g
    have wv : w=v := mem_singleton.mp (mem_product.mp h).1
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp g
    exact L.noLoop v i (((forbidden_mem R b L a z i).mp mem).1.symm.trans wv)
  rw [←card_neighborFinset_eq_degree,neighbors R b L,card_union_of_disjoint elsewhere,
    card_biUnion parts,card_product]
  simp [forbidden_card,card_states]

include L in
theorem edge_count : (graph R b).edgeFinset.card=18*Fintype.card V := by
  classical
  have h := (graph R b).sum_degrees_eq_twice_card_edges
  have all (u : V × State) : (graph R b).degree u=9 := nine R b L u.1 u.2
  simp only [all,sum_const,card_univ,Fintype.card_prod,card_states,nsmul_eq_mul] at h
  change Fintype.card V*4*9=2*(graph R b).edgeFinset.card at h
  omega

theorem double_incidence [Fintype E] [DecidableEq E] (two : ∀ e : E,
    (univ.filter (fun u : V × Port => R.edge u.1 u.2=e)).card=2) (z : E → Bit) :
    ∑ v, charge R z v=0 := by
  classical
  let label (u : V × Port) := R.edge u.1 u.2
  have count (e : E) : (∑ u∈univ.filter (fun u : V × Port => label u=e), z (label u))=0 := by
    rw [sum_congr rfl (fun u hu => congrArg z (mem_filter.mp hu).2)]
    simp [label,two,CharTwo.two_nsmul]
    left; decide
  calc
    _ = ∑ u : V × Port, z (label u) := (Fintype.sum_prod_type ..).symm
    _ = ∑ e : E, ∑ u∈univ.filter (fun u : V × Port => label u=e), z (label u) :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ = _ := by simp [count]

theorem root_gap [Fintype E] [DecidableEq E] [DecidableEq V] (root : V) (two : ∀ e : E,
    (univ.filter (fun u : V × Port => R.edge u.1 u.2=e)).card=2) :
    (∃ A : Finset (V × State), A.card=Fintype.card V ∧
      (graph R (fun _ => 0))ᶜ.IsClique (A : Set (V × State))) ∧
    ¬∃ A : Finset (V × State), A.card=Fintype.card V ∧
      (graph R (fun v => if v=root then 1 else 0))ᶜ.IsClique (A : Set (V × State)) := by
  constructor
  · exact (clique_iff_soluble ..).mpr ⟨fun _ => 0, fun v => by simp [charge]⟩
  · intro g
    obtain ⟨z,ok⟩ := (clique_iff_soluble ..).mp g
    have impossible := double_incidence R two z
    simp [ok] at impossible

end ParityLabelGraph
