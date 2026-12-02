import PEqualNP.Research.PerfectHashFamily
import PEqualNP.Research.SparseCliqueBand
import PEqualNP.Research.DenseCliqueWitness

/-! # One positive order circuit for an entire dense edge band

Keep every vertex having a present edge to all earlier vertices. This always
gives a clique. When h missing edges admit a cover of size k, only O(h-k)
specified vertices need early or late priority to ensure at most k omissions.
-/

namespace DenseCliqueOrders
open Finset SimpleGraph SparseCliqueBand MarkedClique
open scoped Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- A fixed injective labelling breaks ties inside the two priority classes. -/
noncomputable def rank (h : V → C) (D : Finset C) (v : V) : ℕ :=
  if h v∈D then Fintype.card V+(Fintype.equivFin V v).val else (Fintype.equivFin V v).val

theorem rank_injective (h : V → C) (D : Finset C) : Function.Injective (rank h D) := by
  intro u v eq
  have lowU := (Fintype.equivFin V u).isLt
  have lowV := (Fintype.equivFin V v).isLt
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  unfold rank at eq
  split at eq <;> split at eq <;> omega

theorem rank_early {h : V → C} {D : Finset C} {u v : V} (early : h u∉D) (late : h v∈D) :
    rank h D u<rank h D v := by
  have low := (Fintype.equivFin V u).isLt
  simp only [rank,early,late,ite_false,ite_true]
  omega

noncomputable def kept (r : V → ℕ) (G : SimpleGraph V) : Finset V :=
  univ.filter (fun v => ∀ u, r u<r v → G.Adj u v)

theorem kept_clique (r : V → ℕ) (inj : Function.Injective r) (G : SimpleGraph V) :
    G.IsClique (kept r G : Set V) := by
  intro u hu v hv ne
  rcases lt_trichotomy (r u) (r v) with lt|eq|gt
  · exact (mem_filter.mp hv).2 u lt
  · exact (ne (inj eq)).elim
  · exact ((mem_filter.mp hu).2 v gt).symm

def lastEnd (r : V → ℕ) (inj : Function.Injective r) : Sym2 V → V :=
  Sym2.lift ⟨fun u v => if r u<r v then v else u,by
    intro u v
    rcases lt_trichotomy (r u) (r v) with lt|eq|gt
    · simp [lt,not_lt_of_ge lt.le]
    · simp [inj eq]
    · simp [gt,not_lt_of_ge gt.le]⟩

theorem lastEnd_mem (r : V → ℕ) (inj : Function.Injective r) (e : Sym2 V) :
    lastEnd r inj e∈e.toFinset := by
  induction e using Sym2.ind with
  | h u v =>
    change (if r u<r v then v else u)∈_
    split <;> simp

theorem lastEnd_max (r : V → ℕ) (inj : Function.Injective r) (e : Sym2 V) {u : V} (mem : u∈e.toFinset) :
    r u≤r (lastEnd r inj e) := by
  induction e using Sym2.ind with
  | h a b =>
    simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at mem
    change r u≤r (if r a<r b then b else a)
    rcases mem with rfl|rfl <;> split <;> omega

theorem omitted (r : V → ℕ) (inj : Function.Injective r) (G : SimpleGraph V) :
    (kept r G)ᶜ⊆Gᶜ.edgeFinset.image (lastEnd r inj) := by
  classical
  intro v hv
  have no : ¬∀ u, r u<r v → G.Adj u v := by simpa [kept] using hv
  push Not at no
  obtain ⟨u,lt,gap⟩ := no
  have diff : u≠v := fun eq => (lt_irrefl _ (eq ▸ lt))
  refine mem_image.mpr ⟨s(u,v),mem_edgeFinset.mpr (show Gᶜ.Adj u v from ⟨diff,gap⟩),?_⟩
  change (if r u<r v then v else u)=v
  simp [lt]

theorem owner_exists (G : SimpleGraph V) {I : Finset V} (cl : G.IsClique (I : Set V))
    (e : Sym2 V) (mem : e∈Gᶜ.edgeFinset) : ∃ u∈e.toFinset, u∉I := by
  induction e using Sym2.ind with
  | h u v =>
    have bad : Gᶜ.Adj u v := mem_edgeFinset.mp mem
    by_cases ui : u∈I
    · exact ⟨v,by simp,fun vi => bad.2 (cl ui vi bad.1)⟩
    · exact ⟨u,by simp,ui⟩

theorem one_order (G : SimpleGraph V) (k t : ℕ) (kt : k≤Fintype.card V)
    (band : Gᶜ.edgeFinset.card≤k+t) (family : Finset (V → C)) (perfect : Perfect family (4*(t+1)))
    (yes : hasClique (Fintype.card V-k) G) :
    ∃ h∈family, ∃ D : Finset C, Fintype.card V-k≤(kept (rank h D) G).card := by
  classical
  obtain ⟨I,ic,cl⟩ := yes
  let H := Gᶜ.edgeFinset
  let own (e : ↥H) := (owner_exists G cl e e.2).choose
  have hits (e : ↥H) : own e∈e.val.toFinset ∧ own e∉I := (owner_exists G cl e e.2).choose_spec
  have ownerCost : (univ.image own).card≤k := by
    have sub : univ.image own⊆Iᶜ := by
      intro u hu
      obtain ⟨e,_,rfl⟩ := mem_image.mp hu
      exact mem_compl.mpr (hits e).2
    have card := card_le_card sub
    rw [card_compl] at card
    omega
  let s := H.card-k
  have budget : (univ.image own).card+s≤(univ : Finset ↥H).card := by
    have simple : (univ.image own).card≤H.card := card_image_le.trans (by simp)
    have eq : (univ : Finset ↥H).card=H.card := by simp
    rw [eq]
    change (univ.image own).card + (H.card-k) ≤ H.card
    omega
  obtain ⟨B,_,size,saves⟩ := DenseCliqueCoverKernel.image_saving own univ s budget
  let W := B.biUnion (fun e => e.val.toFinset)
  let A := B.image own
  have aw : A⊆W := by
    intro u hu
    obtain ⟨e,eb,rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨e,eb,(hits e).1⟩
  have short : W.card≤4*(t+1) := calc
    _ ≤ ∑ e∈B, e.val.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e∈B, 2 := by
      apply sum_le_sum
      intro e _
      by_cases hd : e.val.IsDiag
      · rw [Sym2.card_toFinset_of_isDiag _ hd]; decide
      · rw [Sym2.card_toFinset_of_not_isDiag _ hd]
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have upper : H.card≤k+t := band
      change B.card * 2 ≤ 4*(t+1)
      change B.card ≤ 2*(H.card-k) at size
      omega
  obtain ⟨h,hf,unique⟩ := perfect W short
  let D := A.image h
  let r := rank h D
  let late := lastEnd r (rank_injective h D)
  have localEnd (e : ↥H) (eb : e∈B) : late e.val∈A := by
    by_contra outside
    have win : late e.val∈W := mem_biUnion.mpr ⟨e,eb,lastEnd_mem _ _ _⟩
    have earlier : h (late e.val)∉D := by
      intro hD
      obtain ⟨u,ua,eq⟩ := mem_image.mp hD
      exact outside (unique (aw ua) win eq ▸ ua)
    have later : h (own e)∈D := mem_image_of_mem _ (mem_image_of_mem _ eb)
    have lt := rank_early earlier later
    have ge := lastEnd_max r (rank_injective h D) e.val (hits e).1
    exact (not_lt_of_ge ge) lt
  let rest := (univ\B).image (fun e : ↥H => late e.val)
  have dom : (kept r G)ᶜ⊆A∪rest := by
    intro v hv
    obtain ⟨e,eh,rfl⟩ := mem_image.mp (omitted r (rank_injective h D) G hv)
    by_cases eb : (⟨e,eh⟩ : ↥H)∈B
    · exact mem_union_left _ (localEnd _ eb)
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e,eh⟩,mem_sdiff.mpr ⟨mem_univ _,eb⟩,rfl⟩)
  have cnt := (card_le_card dom).trans (card_union_le ..)
  have rs : rest.card≤H.card-B.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_coe]
  have ac : A.card+s≤B.card := saves
  rw [card_compl] at cnt
  have hb : B.card≤H.card := by simpa using card_le_univ B
  refine ⟨h,hf,D,?_⟩
  change A.card+(H.card-k)≤B.card at ac
  change Fintype.card V-k≤(kept r G).card
  omega

theorem dense_iff (G : SimpleGraph V) (k t : ℕ) (kt : k≤Fintype.card V)
    (band : Gᶜ.edgeFinset.card≤k+t) (family : Finset (V → C)) (perfect : Perfect family (4*(t+1))) :
    hasClique (Fintype.card V-k) G ↔ ∃ h∈family, ∃ D : Finset C,
      Fintype.card V-k≤(kept (rank h D) G).card :=
  ⟨one_order G k t kt band family perfect,fun ⟨h,_,D,count⟩ =>
    ⟨_,count,kept_clique _ (rank_injective h D) G⟩⟩

end DenseCliqueOrders
