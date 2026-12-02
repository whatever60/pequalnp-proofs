module

public import PEqualNP.Research.DenseCliqueCoverKernel

/-! # Small witnesses on a dense exact clique layer

A saving of t between the number of hyperedges and a cover size is witnessed
on at most 2t hyperedges. This gives a degree-2t sign representation in the
missing-edge bits. All hyperedges in this lemma may have arbitrary positive size.
-/

public section

namespace DenseCliqueCoverKernel
open Finset
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- Compress t collisions in an image into at most 2t domain elements. -/
theorem image_saving (f : I → V) (A : Finset I) (t : ℕ) (saving : (A.image f).card+t≤A.card) :
    ∃ B⊆A, B.card≤2*t ∧ (B.image f).card+t≤B.card := by
  classical
  induction t generalizing A with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ t ih =>
    have bad : ¬Set.InjOn f (A : Set I) := by
      intro inj
      rw [card_image_of_injOn inj] at saving
      omega
    unfold Set.InjOn at bad
    push Not at bad
    obtain ⟨u,hu,v,hv,eq,ne⟩ := bad
    have vr : v∈A.erase u := mem_erase.mpr ⟨ne.symm,hv⟩
    have same : (A.erase u).image f=A.image f := by
      apply Subset.antisymm (image_subset_image (erase_subset ..))
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      by_cases e : z=u
      · subst z; exact mem_image.mpr ⟨v,vr,eq.symm⟩
      · exact mem_image.mpr ⟨z,mem_erase.mpr ⟨e,hz⟩,rfl⟩
    have count := card_erase_add_one hu
    obtain ⟨B,br,len,bs⟩ := ih (A.erase u) (by rw [same]; omega)
    have ba := br.trans (erase_subset ..)
    have ub : u∉B := fun h => (mem_erase.mp (br h)).1 rfl
    by_cases already : f u∈B.image f
    · refine ⟨insert u B,insert_subset hu ba,?_,?_⟩
      · rw [card_insert_of_notMem ub]; omega
      · rw [image_insert,insert_eq_of_mem already,card_insert_of_notMem ub]; omega
    · have vb : v∉B := fun h => already (eq.symm ▸ mem_image_of_mem f h)
      have outside : f v∉B.image f := eq ▸ already
      have unew : u∉insert v B := by simp [ne,ub]
      refine ⟨insert u (insert v B),insert_subset hu (insert_subset hv ba),?_,?_⟩
      · rw [card_insert_of_notMem unew,card_insert_of_notMem vb]; omega
      · rw [image_insert,image_insert,eq,insert_idem,card_insert_of_notMem outside,
          card_insert_of_notMem unew,card_insert_of_notMem vb]
        omega

@[expose] def Saves (F : Family V) (t : ℕ) := ∃ S : Finset V, Hits F S ∧ S.card+t≤F.card

theorem small_witness (G : Family V) (t : ℕ) (nonempty : ∀ e∈G, e.Nonempty) :
    Saves G t ↔ ∃ F⊆G, F.card≤2*t ∧ Saves F t := by
  classical
  constructor
  · rintro ⟨S,hit,save⟩
    let own (e : ↥G) := (hit e e.2).choose
    have chosen (e : ↥G) : own e∈e.val ∧ own e∈S := (hit e e.2).choose_spec
    have used : (univ.image own)⊆S := by
      intro z hz
      obtain ⟨e,_,rfl⟩ := mem_image.mp hz
      exact (chosen e).2
    obtain ⟨B,_,len,bs⟩ := image_saving own univ t (by
      rw [card_univ,Fintype.card_coe]; have := card_le_card used; omega)
    let F := B.image Subtype.val
    have equal : F.card=B.card := card_image_of_injective _ Subtype.val_injective
    refine ⟨F,?_,equal ▸ len,B.image own,?_,equal ▸ bs⟩
    · intro e he
      obtain ⟨u,_,rfl⟩ := mem_image.mp he
      exact u.2
    · intro e he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      exact ⟨own u,(chosen u).1,mem_image_of_mem own hu⟩
  · rintro ⟨F,sub,_,A,ha,saved⟩
    obtain ⟨D,hd,ds⟩ := small_cover (G\F) (fun e he => nonempty e (mem_sdiff.mp he).1)
    have n := card_sdiff_add_card_eq_card sub
    refine ⟨A∪D,?_,by have := card_union_le A D; omega⟩
    intro e he
    by_cases ef : e∈F
    · obtain ⟨v,ve,va⟩ := ha e ef
      exact ⟨v,ve,mem_union_left _ va⟩
    · obtain ⟨v,ve,vd⟩ := hd e (mem_sdiff.mpr ⟨he,ef⟩)
      exact ⟨v,ve,mem_union_right _ vd⟩

end DenseCliqueCoverKernel
