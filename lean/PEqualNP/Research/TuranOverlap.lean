module

public import Mathlib

/-! # A small witness for neighborhood collisions

If a collection of vertex neighborhoods of capacity D has k fewer distinct
vertices than slots, at most 2k of the original rows already have that
deficit. This gives a short certificate above the degree bound for independent
sets. The neighborhood rows may have repeated entries.
-/

public section
namespace TuranOverlap
open Finset
open scoped Classical
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem small_collision (f : A → B) (S : Finset A) (k : ℕ)
    (room : (S.image f).card+k≤S.card) :
    ∃ U⊆S, U.card≤2*k ∧ (U.image f).card+k≤U.card := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,us,v,vs,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt (by omega : (S.image f).card<S.card)
    have erased := card_erase_add_one us
    have smaller := card_le_card (image_subset_image (f := f) (erase_subset u S))
    obtain ⟨T,sub,bound,dup⟩ := ih (S.erase u) (by omega)
    have ut : u∉T := fun mem => notMem_erase _ _ (sub mem)
    have incl : insert u (insert v T)⊆S :=
      insert_subset us (insert_subset vs (sub.trans (erase_subset ..)))
    have ui : u∉insert v T := by simp [ne,ut]
    refine ⟨_,incl,?_,?_⟩
    · have b := card_insert_le v T
      rw [card_insert_of_notMem ui]; omega
    · rw [image_insert,image_insert,eq,insert_idem,card_insert_of_notMem ui]
      by_cases vT : v∈T
      · simp only [insert_eq_of_mem vT,insert_eq_of_mem (mem_image_of_mem f vT)]
        omega
      · have b := card_insert_le (f v) (T.image f)
        rw [card_insert_of_notMem vT]; omega

/-- Enlarging a set cannot destroy any of its excess over its image. -/
theorem deficit_mono (f : A → B) (S T : Finset A) (sub : S⊆T) :
    (T.image f).card+S.card≤(S.image f).card+T.card := by
  have diff : T.image f ⊆ S.image f ∪ (T\S).image f := by
    intro y hy
    obtain ⟨x,xt,rfl⟩ := mem_image.mp hy
    by_cases xs : x∈S
    · exact mem_union_left _ (mem_image_of_mem f xs)
    · exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨xt,xs⟩))
  have cnt := (card_le_card diff).trans (card_union_le ..)
  have im := card_image_le (s := T\S) (f := f)
  have sz := card_sdiff_of_subset sub
  have ord := card_le_card sub
  omega

theorem few_rows {I V : Type*} [DecidableEq I] [DecidableEq V] (D : ℕ)
    (f : I × Fin D → V) (S : Finset I) (k : ℕ)
    (deficit : ((S ×ˢ univ).image f).card+k≤D*S.card) :
    ∃ T⊆S, T.card≤2*k ∧ ((T ×ˢ univ).image f).card+k≤D*T.card := by
  classical
  have cnt (T : Finset I) : (T ×ˢ (univ : Finset (Fin D))).card=D*T.card := by
    simp [Nat.mul_comm]
  obtain ⟨U,us,sz,hit⟩ := small_collision f (S ×ˢ univ) k (by simpa only [cnt] using deficit)
  let T := U.image Prod.fst
  have sub : T⊆S := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (us hx)).1
  have expand : U⊆T ×ˢ univ := fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  have keep := deficit_mono f U (T ×ˢ univ) expand
  rw [cnt] at keep
  exact ⟨T,sub,card_image_le.trans sz,by omega⟩

/-- Closed neighborhoods of size at most D may be enumerated by D slots,
repeating vertices when needed. -/
theorem few_neighborhoods {I V : Type*} [DecidableEq I] [DecidableEq V]
    (D : ℕ) (N : I → Finset V) (nonempty : ∀ i, (N i).Nonempty)
    (bounded : ∀ i, (N i).card≤D) (S : Finset I) (k : ℕ)
    (deficit : (S.biUnion N).card+k≤D*S.card) :
    ∃ T⊆S, T.card≤2*k ∧ (T.biUnion N).card+k≤D*T.card := by
  classical
  have row (i : I) : ∃ f : Fin D → V, ∀ v, (∃ j, f j=v) ↔ v∈N i := by
    letI : Nonempty ↥(N i) := by obtain ⟨v,hv⟩ := nonempty i; exact ⟨⟨v,hv⟩⟩
    obtain ⟨e : ↥(N i) ↪ Fin D⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa using bounded i : Fintype.card ↥(N i)≤Fintype.card (Fin D))
    refine ⟨fun j => (Function.invFun e j).val,fun v => ?_⟩
    constructor
    · rintro ⟨j,rfl⟩
      exact (Function.invFun e j).property
    · intro hv
      refine ⟨e ⟨v,hv⟩,?_⟩
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨v,hv⟩)
  choose g hg using row
  let f (p : I × Fin D) := g p.1 p.2
  have image (T : Finset I) : (T ×ˢ univ).image f=T.biUnion N := by
    ext v
    constructor
    · intro m
      obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp m
      exact mem_biUnion.mpr ⟨i,(mem_product.mp p).1,(hg i _).mp ⟨j,rfl⟩⟩
    · intro m
      obtain ⟨i,it,vi⟩ := mem_biUnion.mp m
      obtain ⟨j,hit⟩ := (hg i v).mpr vi
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨it,mem_univ _⟩,hit⟩
  obtain ⟨T,sub,sz,hit⟩ := few_rows D f S k (by rw [image]; exact deficit)
  exact ⟨T,sub,sz,image T ▸ hit⟩

theorem above_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D r : ℕ) (pos : 0<D) (N : V → Finset V) (nonempty : ∀ v, (N v).Nonempty)
    (bounded : ∀ v, (N v).card≤D) (S : Finset V) (enough : r<S.card)
    (threshold : Fintype.card V≤r*D) :
    ∃ T⊆S, T.card≤2*(r*D-Fintype.card V+1) ∧
      (T.biUnion N).card+(r*D-Fintype.card V+1)≤D*T.card := by
  apply few_neighborhoods D N nonempty bounded S
  have count := card_le_univ (S.biUnion N)
  have mult := Nat.mul_le_mul_left D (show r+1≤S.card from enough)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm D r] at mult
  omega

end TuranOverlap
