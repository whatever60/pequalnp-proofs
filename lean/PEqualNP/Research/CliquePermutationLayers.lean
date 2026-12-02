import Mathlib

/-! # Permutation constraints on one exact CLIQUE edge layer

Each layer is an independent set. Consecutive layers are connected by a
perfect matching specified by a permutation. All other layers are joined
completely. A clique meeting every layer is a consistent choice of states.
Regardless of the permutations, the complement is `3*(width-1)`-regular.
-/

namespace CliquePermutationLayers
open Finset SimpleGraph
open scoped Classical
variable {ι σ : Type*} (T : Equiv.Perm ι) (P : ι → Equiv.Perm σ)

def graph : SimpleGraph (ι × σ) where
  Adj u v := u.1≠v.1 ∧ (T u.1=v.1 → P u.1 u.2=v.2) ∧ (T v.1=u.1 → P v.1 v.2=u.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Section (x : ι → σ) : Prop := ∀ i, x (T i)=P i (x i)

variable [Fintype ι] [Fintype σ]

theorem clique_iff_section (noLoop : ∀ i, T i≠i) :
    (∃ A : Finset (ι × σ), A.card=Fintype.card ι ∧ (graph T P).IsClique (A : Set (ι × σ))) ↔
      ∃ x : ι → σ, Section T P x := by
  classical
  constructor
  · rintro ⟨A,size,c⟩
    have inj : Set.InjOn Prod.fst (A : Set (ι × σ)) := by
      intro u hu v hv eq
      by_contra ne
      exact (c hu hv ne).1 eq
    have total : A.image Prod.fst=univ := eq_univ_of_card _ (by rw [card_image_of_injOn inj,size])
    have all (i : ι) : ∃ a, (i,a)∈ A := by
      have mem : i∈A.image Prod.fst := total.symm ▸ mem_univ i
      obtain ⟨⟨j,a⟩,inA,eq⟩ := mem_image.mp mem
      exact ⟨a,eq ▸ inA⟩
    choose x chooseX using all
    refine ⟨x, fun i => ?_⟩
    have ne : (i,x i)≠(T i,x (T i)) := fun eq => noLoop i (congrArg Prod.fst eq).symm
    exact ((c (chooseX i) (chooseX (T i)) ne).2.1 rfl).symm
  · rintro ⟨x,ok⟩
    let A := univ.image (fun i : ι => (i,x i))
    refine ⟨A,(card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)).trans card_univ,?_⟩
    intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    refine ⟨fun eq => ne (congrArg (fun h => (h,x h)) eq),fun eq => ?_,fun eq => ?_⟩
    · exact (ok i).symm.trans (congrArg x eq)
    · exact (ok j).symm.trans (congrArg x eq)

noncomputable def others (i : ι) (a : σ) : Finset (ι × σ) :=
  (univ.erase a).map ⟨Prod.mk i,fun _ _ eq => congrArg Prod.snd eq⟩

@[simp] theorem mem_others (i j : ι) (a b : σ) : (j,b)∈others i a ↔ j=i ∧ b≠a := by
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := mem_map.mp h
    have eq : (i,z)=(j,b) := e
    exact ⟨(congrArg Prod.fst eq).symm, fun h => (mem_erase.mp hz).1 ((congrArg Prod.snd eq).trans h)⟩
  · rintro ⟨rfl,ne⟩
    exact mem_map.mpr ⟨b,mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩

@[simp] theorem card_others (i : ι) (a : σ) : (others i a).card=Fintype.card σ-1 := by
  simp [others]

theorem disj_others {i j : ι} (ne : i≠j) (a b : σ) : Disjoint (others i a) (others j b) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨k,z⟩ h g
  exact ne (((mem_others ..).mp h).1.symm.trans ((mem_others ..).mp g).1)

theorem complement_neighbors (noLoop : ∀ i, T i≠i) (noTwo : ∀ i, T (T i)≠i) (i : ι) (a : σ) :
    (graph T P)ᶜ.neighborFinset (i,a)=
      (others i a∪others (T i) (P i a))∪others (T.symm i) ((P (T.symm i)).symm a) := by
  classical
  ext v
  obtain ⟨j,b⟩ := v
  rw [(graph T P)ᶜ.mem_neighborFinset]
  change (((i,a)≠(j,b)) ∧ ¬(i≠j ∧ (T i=j → P i a=b) ∧ (T j=i → P j b=a))) ↔ _
  simp only [Prod.mk.injEq,mem_union,mem_others]
  have rev : T j=i ↔ j=T.symm i := ⟨fun h => (T.symm_apply_eq.mpr h.symm).symm,
    fun h => h ▸ T.apply_symm_apply i⟩
  have states (h : j=T.symm i) : P j b=a ↔ b=(P (T.symm i)).symm a := by
    subst j; exact ⟨fun eq => ((P _).symm_apply_eq.mpr eq.symm).symm,
      fun eq => eq ▸ (P _).apply_symm_apply a⟩
  by_cases same : j=i
  · subst j
    have f := noLoop i
    have prev : i≠T.symm i := fun h => f ((congrArg T h).trans (T.apply_symm_apply i))
    simp only [f,Ne.symm f,prev,not_true_eq_false,false_and,false_or,or_false,true_and,and_false]
    simp [ne_eq,Prod.ext_iff,eq_comm]
  by_cases next : j=T i
  · subst j
    have prev : T i≠T.symm i := fun h => noTwo i ((congrArg T h).trans (T.apply_symm_apply i))
    simp [noLoop i,Ne.symm (noLoop i),noTwo i,prev,ne_comm]
  by_cases prev : j=T.symm i
  · subst j
    have ni : T.symm i≠i := fun e => noLoop i (by simpa only [Equiv.apply_symm_apply] using (congrArg T e).symm)
    have nn : T i≠T.symm i := fun e => noTwo i (by simpa only [Equiv.apply_symm_apply] using congrArg T e)
    have eqstate := states rfl
    simp [Ne.symm ni,ni,nn,Ne.symm nn,Equiv.apply_symm_apply,eqstate,Prod.ext_iff]
  · have tj : T j≠i := fun h => prev (rev.mp h)
    simp [same,Ne.symm same,next,Ne.symm next,prev,tj]

theorem complement_degree (noLoop : ∀ i, T i≠i) (noTwo : ∀ i, T (T i)≠i) (v : ι × σ) :
    (graph T P)ᶜ.degree v=3*(Fintype.card σ-1) := by
  classical
  obtain ⟨i,a⟩ := v
  have prev : i≠T.symm i := fun eq => noLoop i ((congrArg T eq).trans (T.apply_symm_apply i))
  have both : T i≠T.symm i := fun eq => noTwo i ((congrArg T eq).trans (T.apply_symm_apply i))
  rw [←card_neighborFinset_eq_degree,complement_neighbors T P noLoop noTwo,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨disj_others prev ..,disj_others both ..⟩),
    card_union_of_disjoint (disj_others (noLoop i).symm ..)]
  simp only [card_others]; omega

theorem layer_weight (noLoop : ∀ i, T i≠i) (noTwo : ∀ i, T (T i)≠i) :
    2*(graph T P).edgeFinset.card=(Fintype.card ι*Fintype.card σ)*
      (Fintype.card ι*Fintype.card σ-1-3*(Fintype.card σ-1)) := by
  classical
  have atV (v : ι × σ) : (graph T P).degree v=Fintype.card ι*Fintype.card σ-1-3*(Fintype.card σ-1) := by
    have d := complement_degree T P noLoop noTwo v
    have all := (graph T P).degree_compl v
    have max := (graph T P).degree_lt_card_verts v
    rw [Fintype.card_prod] at all max
    omega
  have count := (graph T P).sum_degrees_eq_twice_card_edges
  simpa only [atV,sum_const,card_univ,Fintype.card_prod,smul_eq_mul] using count.symm

/-- Changing the names of the states within each layer is a graph isomorphism. -/
def rename {Q : ι → Equiv.Perm σ} (R : ι → Equiv.Perm σ)
    (commutes : ∀ i a, R (T i) (P i a)=Q i (R i a)) : graph T P ≃g graph T Q where
  toEquiv := { toFun := fun u => (u.1,R u.1 u.2), invFun := fun u => (u.1,(R u.1).symm u.2),
               left_inv := fun _ => by simp, right_inv := fun _ => by simp }
  map_rel_iff' := by
    intro u v
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    have step (i j : ι) (a b : σ) : (T i=j → Q i (R i a)=R j b) ↔ (T i=j → P i a=b) := by
      by_cases eq : T i=j
      · subst j; simp only [true_implies,←commutes,Equiv.apply_eq_iff_eq]
      · simp [eq]
    exact and_congr_right' (and_congr (step ..) (step ..))

end CliquePermutationLayers
