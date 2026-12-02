module

public import Mathlib

/-! # Verification of a hidden partition using positive tests

The same-class and different-class signals recover an equivalence relation
when they are disjoint. One representative per class counts its classes.
The marked region can contain arbitrary exceptional vertices. Bounding its
independence number pays for the marked classes and proves the full bound.
-/

public section

namespace TuranCertificate
open Finset SimpleGraph
open scoped Classical

variable {U : Type*}

theorem recover (I O : U → U → Prop)
    (total : ∀ u v, I u v ∨ O u v) (dis : ∀ u v, ¬(I u v ∧ O u v))
    (refl : ∀ u, I u u) (symm : ∀ u v, I u v → I v u)
    (triples : ∀ u v w, O u v ∨ O v w ∨ I u w) :
    ∃ s : Setoid U, (∀ u v, I u v ↔ (Quotient.mk s u=Quotient.mk s v)) ∧
      ∀ u v, O u v ↔ (Quotient.mk s u≠Quotient.mk s v) := by
  let s : Setoid U := ⟨I,⟨refl,fun h => symm _ _ h,fun {u v w} uv vw =>
    ((triples u v w).resolve_left (fun no => dis u v ⟨uv,no⟩)).resolve_left
      (fun no => dis v w ⟨vw,no⟩)⟩⟩
  have yes (u v : U) : I u v ↔ Quotient.mk s u=Quotient.mk s v :=
    ⟨fun h => @Quotient.sound U s u v h,fun h => @Quotient.exact U s u v h⟩
  refine ⟨s,yes,fun u v => ⟨fun o eq => dis u v ⟨(yes u v).mpr eq,o⟩,?_⟩⟩
  exact fun ne => (total u v).resolve_left (fun i => ne ((yes u v).mp i))

section Roots
variable [Fintype U] [LinearOrder U] {P : Type*} [DecidableEq P]
noncomputable def nonroots (label : U → P) := univ.filter (fun v => ∃ u<v, label u=label v)

theorem count_roots (label : U → P) :
    (univ.image label).card+(nonroots label).card=Fintype.card U := by
  classical
  let R := (nonroots label)ᶜ
  have root (u : U) : u∈R ↔ ¬∃ v<u, label v=label u := by simp [R,nonroots]
  have inj : Set.InjOn label (R : Set U) := by
    intro u hu v hv eq
    rcases lt_trichotomy u v with uv|same|vu
    · exact ((root v).mp hv ⟨u,uv,eq⟩).elim
    · exact same
    · exact ((root u).mp hu ⟨v,vu,eq.symm⟩).elim
  have all : R.image label=univ.image label := by
    apply Subset.antisymm (image_subset_iff.mpr (fun u _ => mem_image_of_mem _ (mem_univ u)))
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    let S := univ.filter (fun u => label u=label v)
    have sn : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    let w := S.min' sn
    have side : label w=label v := (mem_filter.mp (min'_mem S sn)).2
    refine mem_image.mpr ⟨w,(root w).mpr ?_,side⟩
    rintro ⟨x,lt,eq⟩
    exact (not_lt_of_ge (min'_le S x (mem_filter.mpr ⟨mem_univ _,eq.trans side⟩))) lt
  rw [←all,card_image_of_injOn inj]
  change (nonroots label)ᶜ.card+(nonroots label).card=Fintype.card U
  rw [card_compl]
  exact Nat.sub_add_cancel (card_le_univ _)
end Roots

variable {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
noncomputable def marked (U : Finset V) (label : V → P) (D : Finset P) :=
  univ.filter (fun v => v∉U ∨ label v∈D)

theorem certificate (H : SimpleGraph V) (U : Finset V) (label : V → P) (D : Finset P) (r : ℕ)
    (classes : (U.image label).card≤r) (present : D⊆U.image label)
    (ordinary : ∀ u∈U, ∀ v∈U, u≠v → label u∉D → label u=label v → H.Adj u v)
    (inside : ∀ S : Finset V, S.card=D.card+1 → S⊆marked U label D →
      ∃ u∈S, ∃ v∈S, H.Adj u v)
    (A : Finset V) (stable : ∀ u∈A, ∀ v∈A, ¬H.Adj u v) : A.card≤r := by
  classical
  let M := marked U label D
  have markedCount : (A∩M).card≤D.card := by
    by_contra! many
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show D.card+1≤(A∩M).card by omega)
    obtain ⟨u,us,v,vs,edge⟩ := inside S sz (sub.trans inter_subset_right)
    exact stable _ (mem_inter.mp (sub us)).1 _ (mem_inter.mp (sub vs)).1 edge
  have valid (v : V) (hv : v∈A\M) : v∈A ∧ v∈U ∧ label v∉D := by
    have mem := mem_sdiff.mp hv
    refine ⟨mem.1,?_,?_⟩
    · by_contra out; exact mem.2 (mem_filter.mpr ⟨mem_univ _,Or.inl out⟩)
    · intro marked'; exact mem.2 (mem_filter.mpr ⟨mem_univ _,Or.inr marked'⟩)
  have inj : Set.InjOn label ((A\M : Finset V) : Set V) := by
    intro u hu v hv eq
    by_contra ne
    exact stable _ (valid _ hu).1 _ (valid _ hv).1
      (ordinary _ (valid _ hu).2.1 _ (valid _ hv).2.1 ne (valid _ hu).2.2 eq)
  have inc : (A\M).image label⊆(U.image label)\D := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ (valid _ hv).2.1,(valid _ hv).2.2⟩
  have bound := card_le_card inc
  rw [card_image_of_injOn inj,card_sdiff_of_subset present] at bound
  have subsetSize := card_le_card present
  have eq := card_sdiff_add_card_inter A M
  omega

end TuranCertificate
