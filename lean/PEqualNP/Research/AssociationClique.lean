module

public import Mathlib

/-! # Isomorphism as a clique, with an exact edge count

The association graph matches ordered vertices of two graphs. A maximum
transversal is an isomorphism. The edge count depends only on the two
orders and the two edge counts.
-/

public section

namespace AssociationClique
open Finset SimpleGraph
open scoped Classical
variable {V W : Type*} (A : SimpleGraph V) (B : SimpleGraph W)

def graph : SimpleGraph (V × W) where
  Adj u v := u.1≠v.1 ∧ u.2≠v.2 ∧ (A.Adj u.1 v.1 ↔ B.Adj u.2 v.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,⟨fun a => (h.2.2.mp a.symm).symm,fun b => (h.2.2.mpr b.symm).symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_iff (u v : V × W) :
    (graph A B).Adj u v ↔ u.1≠v.1 ∧ u.2≠v.2 ∧ (A.Adj u.1 v.1 ↔ B.Adj u.2 v.2) := Iff.rfl

theorem left_inj {S : Finset (V × W)} (cl : (graph A B).IsClique (S : Set (V × W))) :
    Set.InjOn Prod.fst (S : Set (V × W)) := by
  intro u hu v hv eq
  by_contra ne
  exact (cl hu hv ne).1 eq

variable [Fintype V] [Fintype W]

theorem clique_bound {S : Finset (V × W)} (cl : (graph A B).IsClique (S : Set (V × W))) :
    S.card≤Fintype.card V := by
  classical
  rw [←card_image_of_injOn (left_inj A B cl)]
  exact card_le_univ _

theorem clique_iff_iso (len : Fintype.card V=Fintype.card W) :
    (∃ S : Finset (V × W), S.card=Fintype.card V ∧ (graph A B).IsClique (S : Set (V × W))) ↔
      Nonempty (A ≃g B) := by
  classical
  constructor
  · rintro ⟨S,sz,cl⟩
    have all : S.image Prod.fst=univ := eq_univ_of_card _ (by rw [card_image_of_injOn (left_inj A B cl),sz])
    have one (v : V) : ∃ w, (v,w)∈S := by
      obtain ⟨⟨u,w⟩,mem,e⟩ := mem_image.mp (all.symm ▸ mem_univ v)
      have eq : u=v := e
      exact ⟨w,eq ▸ mem⟩
    choose f chosen using one
    have validPair (u v : V) (ne : u≠v) := cl (chosen u) (chosen v) (fun e => ne (congrArg Prod.fst e))
    have inj : Function.Injective f := by
      intro u v eq
      by_contra ne
      exact (validPair u v ne).2.1 eq
    let iso := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,len⟩)
    exact ⟨{ toEquiv := iso, map_rel_iff' := by
              intro u v
              by_cases eq : u=v
              · subst v; simp
              · exact (validPair u v eq).2.2.symm }⟩
  · rintro ⟨e⟩
    let S := univ.image (fun u : V => (u,e u))
    refine ⟨S,(card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).trans card_univ,?_⟩
    intro u hu v hv ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    have diff : x≠y := fun h => ne (congrArg (fun z => (z,e z)) h)
    exact ⟨diff,fun h => diff (e.injective h),e.map_adj_iff.symm⟩

theorem neighbors (v : V) (w : W) :
    (graph A B).neighborFinset (v,w)=(A.neighborFinset v ×ˢ B.neighborFinset w) ∪
      (Aᶜ.neighborFinset v ×ˢ Bᶜ.neighborFinset w) := by
  classical
  ext ⟨u,z⟩
  simp only [mem_neighborFinset,adj_iff,mem_union,mem_product,compl_adj]
  constructor
  · rintro ⟨vu,wz,agree⟩
    by_cases h : A.Adj v u
    · exact Or.inl ⟨h,agree.mp h⟩
    · exact Or.inr ⟨⟨vu,h⟩,wz,fun b => h (agree.mpr b)⟩
  · rintro (⟨a,b⟩|⟨⟨vu,a⟩,wz,b⟩)
    · exact ⟨a.ne,b.ne,iff_of_true a b⟩
    · exact ⟨vu,wz,iff_of_false a b⟩

theorem degree (v : V) (w : W) :
    (graph A B).degree (v,w)=A.degree v*B.degree w+Aᶜ.degree v*Bᶜ.degree w := by
  classical
  rw [←card_neighborFinset_eq_degree,neighbors,card_union_of_disjoint,card_product,card_product]
  · simp
  · apply disjoint_product.mpr (Or.inl ?_)
    exact disjoint_left.mpr fun u h hc => ((Aᶜ.mem_neighborFinset v u).mp hc).2 ((A.mem_neighborFinset v u).mp h)

theorem edges :
    (graph A B).edgeFinset.card=2*(A.edgeFinset.card*B.edgeFinset.card+
      Aᶜ.edgeFinset.card*Bᶜ.edgeFinset.card) := by
  classical
  have h := (graph A B).sum_degrees_eq_twice_card_edges
  simp only [Fintype.sum_prod_type,degree,sum_add_distrib,←mul_sum,←sum_mul,
    A.sum_degrees_eq_twice_card_edges,B.sum_degrees_eq_twice_card_edges,
    Aᶜ.sum_degrees_eq_twice_card_edges,Bᶜ.sum_degrees_eq_twice_card_edges] at h
  nlinarith only [h]

end AssociationClique
