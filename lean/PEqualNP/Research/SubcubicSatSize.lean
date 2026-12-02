module

public import PEqualNP.Research.SubcubicSatClique

/-! # Exact edge count and maximum degree of the SAT conflict graph -/

public section

namespace SubcubicSatClique
open Finset SimpleGraph
open scoped Classical
variable {C : Type*} [Fintype C]
variable (T : Equiv.Perm (Occ C)) (want : Occ C → Bool)

/-- The opposite state in the neighboring position of a variable cycle. -/
def partner (o : Occ C) (b : Bool) : Occ C := if b then T o else T.symm o

noncomputable def varNeighbors (o : Occ C) (b : Bool) : Finset (Vertex C) :=
  {Sum.inl (o,!b),Sum.inl (partner T o b,!b)} ∪
    (if b=want o then ∅ else {Sum.inr o})

theorem partner_ne (moves : ∀ o, T o≠o) (o : Occ C) (b : Bool) : partner T o b≠o := by
  cases b
  · intro e
    exact moves o ((congrArg T e).symm.trans (T.apply_symm_apply o))
  · exact moves o

theorem var_neighbors (o : Occ C) (b : Bool) :
    (graph T want).neighborFinset (.inl (o,b))=varNeighbors T want o b := by
  classical
  ext v
  rw [mem_neighborFinset]
  rcases v with ⟨p,a⟩|p
  · rw [adj_var_var]
    have inv : T p=o ↔ p=T.symm o := ⟨fun e => (T.symm_apply_eq.mpr e.symm).symm,
      fun e => e ▸ T.apply_symm_apply o⟩
    cases b <;> cases a <;> by_cases h : want o=true <;>
      simp [varNeighbors,partner,inv,h,eq_comm] <;> grind
  · rw [adj_var_clause]
    by_cases eq : o=p
    · subst p
      by_cases h : b=want o <;> simp [varNeighbors,h]
    · by_cases h : b=want o <;> simp [varNeighbors,h,eq,Ne.symm eq]

def sameClause (c : C) (i : Fin 3) : Finset (Vertex C) :=
  (univ.erase i).map ⟨fun j => Sum.inr (c,j),fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

theorem mem_sameClause (c p : C) (i j : Fin 3) :
    Sum.inr (p,j)∈sameClause c i ↔ c=p ∧ i≠j := by
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := mem_map.mp h
    have eq : (c,r)=(p,j) := Sum.inr.inj e
    exact ⟨congrArg Prod.fst eq,fun ij => (mem_erase.mp hr).1 ((congrArg Prod.snd eq).trans ij.symm)⟩
  · rintro ⟨rfl,diff⟩
    exact mem_map.mpr ⟨j,mem_erase.mpr ⟨diff.symm,mem_univ _⟩,rfl⟩

theorem var_not_mem_sameClause (c : C) (i : Fin 3) (o : Occ C) (b : Bool) :
    Sum.inl (o,b)∉sameClause c i := by
  intro h
  obtain ⟨_,_,e⟩ := mem_map.mp h
  cases e

theorem clause_neighbors (o : Occ C) :
    (graph T want).neighborFinset (.inr o)=insert (.inl (o,!want o)) (sameClause o.1 o.2) := by
  classical
  ext v
  rw [mem_neighborFinset,mem_insert]
  rcases v with ⟨p,a⟩|⟨c,i⟩
  · rw [adj_clause_var]
    simp only [var_not_mem_sameClause,or_false,Sum.inl.injEq,Prod.mk.injEq]
    cases a <;> cases want o <;> simp
  · rw [adj_clause_clause]
    simp only [Sum.inr.injEq,Sum.inr_ne_inl,false_or,mem_sameClause]

theorem var_degree (moves : ∀ o, T o≠o) (o : Occ C) (b : Bool) :
    (graph T want).degree (.inl (o,b))=2+(if b=want o then 0 else 1) := by
  classical
  have ne : (Sum.inl (o,!b) : Vertex C)≠Sum.inl (partner T o b,!b) :=
    fun e => partner_ne T moves o b (congrArg Prod.fst (Sum.inl.inj e)).symm
  rw [←card_neighborFinset_eq_degree,var_neighbors,varNeighbors]
  by_cases h : b=want o
  · rw [ite_eq_left h,ite_eq_left h,union_empty,add_zero]; exact card_pair ne
  · rw [if_neg h,if_neg h,card_union_of_disjoint]
    · simp [ne]
    · simp

theorem clause_degree (o : Occ C) : (graph T want).degree (.inr o)=3 := by
  classical
  rw [←card_neighborFinset_eq_degree,clause_neighbors,card_insert_of_notMem (var_not_mem_sameClause o.1 o.2 o (!want o))]
  simp [sameClause]

theorem subcubic (moves : ∀ o, T o≠o) (u : Vertex C) : (graph T want).degree u≤3 := by
  cases u with
  | inl v => rw [var_degree T want moves]; split <;> decide
  | inr o => rw [clause_degree]

theorem size_vertices : Fintype.card (Vertex C)=9*Fintype.card C := by
  simp only [Vertex,Occ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega

theorem size_edges (moves : ∀ o, T o≠o) : (graph T want).edgeFinset.card=12*Fintype.card C := by
  classical
  have pair (o : Occ C) : (∑ b : Bool, (graph T want).degree (.inl (o,b)))=5 := by
    simp only [Fintype.sum_bool,var_degree T want moves]
    cases want o <;> decide
  have hs := (graph T want).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hs
  simp only [Fintype.sum_prod_type,pair,clause_degree,sum_const,card_univ,
    nsmul_eq_mul,Occ,Fintype.card_prod,Fintype.card_fin] at hs
  change Fintype.card C*3*5+Fintype.card C*3*3=2*(graph T want).edgeFinset.card at hs
  omega

end SubcubicSatClique
