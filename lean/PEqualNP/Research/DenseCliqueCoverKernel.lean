module

public import Mathlib

/-! # Vertex cover parameterized by savings below one vertex per edge

A maximal packing of disjoint pairs of incident edges either pays for the
requested savings, or leaves a matching and a core on at most six times the
requested savings. At an exact dense half-clique layer this bounds the
ordinary decision cost, and hence the monotone cost of its total extension.
-/

public section

namespace DenseCliqueCoverKernel
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) [DecidableEq V] := Finset (Finset V)
@[expose] def Two (G : Family V) := ∀ e∈G, e.card=2
@[expose] def Hits (G : Family V) (S : Finset V) := ∀ e∈G, ∃ v∈e, v∈S
@[expose] def Separated (M : Family V) := ∀ e∈M, ∀ f∈M, e≠f → Disjoint e f

/-- Greedily remove two incident edges at a time. `C` supplies one common
endpoint for each removed pair and `X` contains all their endpoints. -/
theorem packing (G : Family V) (two : Two G) :
    ∃ (M : Family V) (r : ℕ) (C X : Finset V), M⊆G ∧ Separated M ∧
      G.card=M.card+2*r ∧ C.card≤r ∧ X.card≤3*r ∧
      ∀ e∈G, e∉M → e⊆X ∧ ∃ v∈e, v∈C := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases done : Separated G
    · exact ⟨G,0,∅,∅,Subset.rfl,done,by simp,by simp,by simp,fun _ h no => (no h).elim⟩
    unfold Separated at done
    push Not at done
    obtain ⟨e,he,f,hf,ne,overlap⟩ := done
    obtain ⟨v,ve,vf⟩ := not_disjoint_iff.mp overlap
    let R := (G.erase e).erase f
    have re : R⊆G := (erase_subset ..).trans (erase_subset ..)
    have eout : e∉R := fun h => notMem_erase e G (erase_subset _ _ h)
    have lt : R ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨re,fun h => eout (h.symm ▸ he)⟩
    obtain ⟨M,r,C,X,sub,sep,size,cc,xc,rest⟩ := ih R lt (fun z hz => two z (re hz))
    have ff : f∈G.erase e := mem_erase.mpr ⟨ne.symm,hf⟩
    have count : R.card+2=G.card := by
      have one := card_erase_add_one ff
      have two' := card_erase_add_one he
      change ((G.erase e).erase f).card+2=G.card; omega
    have triple : (e∪f).card≤3 := by
      have nz := card_pos.mpr (show (e∩f).Nonempty from ⟨v,mem_inter.mpr ⟨ve,vf⟩⟩)
      have eq := card_union_add_card_inter e f
      have ee := two e he
      have fe := two f hf
      omega
    refine ⟨M,r+1,insert v C,X∪(e∪f),sub.trans re,sep,by omega,(card_insert_le ..).trans (by omega),
      (card_union_le ..).trans (by omega),?_⟩
    intro z hz out
    by_cases ze : z=e
    · subst z; exact ⟨(subset_union_left ..).trans (subset_union_right ..),v,ve,mem_insert_self ..⟩
    by_cases zf : z=f
    · subst z; exact ⟨(subset_union_right ..).trans (subset_union_right ..),v,vf,mem_insert_self ..⟩
    obtain ⟨inc,w,wz,wc⟩ := rest z (mem_erase.mpr ⟨zf,mem_erase.mpr ⟨ze,hz⟩⟩) out
    exact ⟨inc.trans (subset_union_left ..),w,wz,mem_insert_of_mem wc⟩

theorem small_cover (M : Family V) (nonempty : ∀ e∈M, e.Nonempty) :
    ∃ C : Finset V, Hits M C ∧ C.card≤M.card := by
  classical
  let pick (e : ↥M) := (nonempty e e.2).choose
  let C := univ.image pick
  refine ⟨C,?_,card_image_le.trans (by simp)⟩
  intro e he
  exact ⟨pick ⟨e,he⟩,(nonempty e he).choose_spec,mem_image.mpr ⟨⟨e,he⟩,mem_univ _,rfl⟩⟩

theorem matching_hits (M : Family V) (sep : Separated M) (S : Finset V) (covers : Hits M S) :
    M.card≤S.card := by
  classical
  let pick (e : ↥M) := (covers e e.2).choose
  have chosen (e : ↥M) : pick e∈e.val ∧ pick e∈S := (covers e e.2).choose_spec
  let f (e : ↥M) : ↥S := ⟨pick e,(chosen e).2⟩
  have inj : Function.Injective f := by
    intro e g eq
    by_contra diff
    have ne : e.val≠g.val := fun h => diff (Subtype.ext h)
    have same : pick e=pick g := congrArg Subtype.val eq
    exact disjoint_left.mp (sep _ e.2 _ g.2 ne) (chosen e).1 (same.symm ▸ (chosen g).1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem matching_core (M : Family V) (two : Two M) (sep : Separated M) (X : Finset V) :
    ∃ (W : Finset V) (L : Family V), X⊆W ∧ W.card≤2*X.card ∧ L⊆M ∧
      (∀ e∈L, Disjoint e W) ∧ (∀ e∈M, e∉L → e⊆W) := by
  classical
  let B := M.filter (fun e => (e∩X).Nonempty)
  let L := M\B
  let W := X∪B.biUnion (fun e => e\X)
  have bh : Hits B X := by
    intro e he
    obtain ⟨v,h⟩ := (mem_filter.mp he).2
    exact ⟨v,(mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have sub : B⊆M := filter_subset ..
  have count := matching_hits B (fun e he f hf => sep e (sub he) f (sub hf)) X bh
  have extra : (B.biUnion (fun e => e\X)).card≤B.card := calc
    _ ≤ ∑ e∈B, (e\X).card := card_biUnion_le
    _ ≤ ∑ _e∈B, 1 := by
      apply sum_le_sum
      intro e he
      have nz := card_pos.mpr (mem_filter.mp he).2
      have eq := card_sdiff_add_card_inter e X
      have sz := two e (sub he)
      omega
    _ = _ := by simp
  refine ⟨W,L,subset_union_left ..,(card_union_le ..).trans (by omega),sdiff_subset,?_,?_⟩
  · intro e he
    obtain ⟨em,eb⟩ := mem_sdiff.mp he
    apply disjoint_left.mpr
    intro v ve vw
    rcases mem_union.mp vw with vx | vz
    · exact eb (mem_filter.mpr ⟨em,⟨v,mem_inter.mpr ⟨ve,vx⟩⟩⟩)
    · obtain ⟨f,fb,vf⟩ := mem_biUnion.mp vz
      exact disjoint_left.mp (sep _ em _ (sub fb) (fun eq => eb (eq ▸ fb))) ve (mem_sdiff.mp vf).1
  · intro e em el v ve
    have eb : e∈B := by by_contra out; exact el (mem_sdiff.mpr ⟨em,out⟩)
    by_cases vx : v∈X
    · exact mem_union_left _ vx
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e,eb,mem_sdiff.mpr ⟨ve,vx⟩⟩)

/-- A separated matching outside the core charges exactly one cover vertex per edge. -/
theorem compress_iff (G L : Family V) (W : Finset V) (k : ℕ)
    (two : Two G) (sub : L⊆G) (sep : Separated L)
    (away : ∀ e∈L, Disjoint e W) (inside : ∀ e∈G, e∉L → e⊆W) :
    (∃ S : Finset V, Hits G S ∧ S.card≤k) ↔
      ∃ A⊆W, Hits (G\L) A ∧ A.card+L.card≤k := by
  classical
  constructor
  · rintro ⟨S,cover,sk⟩
    have outHits : Hits L (S\W) := by
      intro e el
      obtain ⟨v,ve,vs⟩ := cover e (sub el)
      exact ⟨v,ve,mem_sdiff.mpr ⟨vs,fun vw => disjoint_left.mp (away e el) ve vw⟩⟩
    have low := matching_hits L sep (S\W) outHits
    have sizes := card_sdiff_add_card_inter S W
    refine ⟨S∩W,inter_subset_right,?_,by omega⟩
    intro e he
    obtain ⟨eg,el⟩ := mem_sdiff.mp he
    obtain ⟨v,ve,vs⟩ := cover e eg
    exact ⟨v,ve,mem_inter.mpr ⟨vs,inside e eg el ve⟩⟩
  · rintro ⟨A,_,ac,ak⟩
    obtain ⟨B,bc,bcnt⟩ := small_cover L (fun e he => card_pos.mp (by rw [two _ (sub he)]; decide))
    refine ⟨A∪B,?_,(card_union_le ..).trans (by omega)⟩
    intro e he
    by_cases el : e∈L
    · obtain ⟨v,ve,vb⟩ := bc e el
      exact ⟨v,ve,mem_union_right _ vb⟩
    · obtain ⟨v,ve,va⟩ := ac e (mem_sdiff.mpr ⟨he,el⟩)
      exact ⟨v,ve,mem_union_left _ va⟩

/-- Either the requested saving is already available or the cover decision
is exactly equivalent to a bounded decision inside a core of size below 6t. -/
theorem kernel (G : Family V) (two : Two G) (k t : ℕ) (layer : G.card=k+t) :
    (∃ S : Finset V, Hits G S ∧ S.card≤k) ∨
    ∃ (W : Finset V) (L : Family V), W.card<6*t ∧ L⊆G ∧ Separated L ∧
      (∀ e∈L, Disjoint e W) ∧ (∀ e∈G, e∉L → e⊆W) ∧
      ((∃ S : Finset V, Hits G S ∧ S.card≤k) ↔
        ∃ A⊆W, Hits (G\L) A ∧ A.card+L.card≤k) := by
  classical
  obtain ⟨M,r,C,X,sub,sep,size,cc,xc,rest⟩ := packing G two
  by_cases pay : t≤r
  · left
    obtain ⟨B,bc,bcnt⟩ := small_cover M (fun e he => card_pos.mp (by rw [two _ (sub he)]; decide))
    refine ⟨B∪C,?_,(card_union_le ..).trans (by omega)⟩
    intro e he
    by_cases em : e∈M
    · obtain ⟨v,ve,vb⟩ := bc e em
      exact ⟨v,ve,mem_union_left _ vb⟩
    · obtain ⟨v,ve,vc⟩ := (rest e he em).2
      exact ⟨v,ve,mem_union_right _ vc⟩
  · right
    obtain ⟨W,L,xw,wc,lm,away,within⟩ := matching_core M (fun e he => two e (sub he)) sep X
    have inside (e : Finset V) (eg : e∈G) (el : e∉L) : e⊆W := by
      by_cases em : e∈M
      · exact within e em el
      · exact (rest e eg em).1.trans xw
    have sepL : Separated L := fun e he f hf => sep e (lm he) f (lm hf)
    exact ⟨W,L,by omega,lm.trans sub,sepL,away,inside,compress_iff G L W k two (lm.trans sub) sepL away inside⟩

end DenseCliqueCoverKernel
