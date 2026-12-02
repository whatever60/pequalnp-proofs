module

public import PEqualNP.Research.SubcubicSatClique

/-! # Rounding nearly saturating independent sets

Each lost variable slot can invalidate at most the number of occurrences
of that variable. All unaffected cycles give a consistent assignment and
each unaffected selected clause vertex witnesses a satisfied clause.
-/

public section

namespace SubcubicSatClique
open Finset
open scoped Classical
variable {C I : Type*} [Fintype C] [DecidableEq I]
variable (T : Equiv.Perm (Occ C)) (want : Occ C → Bool)

@[expose] noncomputable def unsatisfied (x : Occ C → Bool) : Finset C :=
  univ.filter (fun c => ∀ i, x (c,i)≠want (c,i))

theorem rounding {A : Finset (Vertex C)} (ok : Stable T want A)
    (varOf : Occ C → I) (stays : ∀ o, varOf (T o)=varOf o) (D : ℕ)
    (bound : ∀ i, (univ.filter (fun o => varOf o=i)).card≤D) :
    ∃ (x : Occ C → Bool) (u q : ℕ), (∀ o, x (T o)=x o) ∧
      A.card+u+q=4*Fintype.card C ∧ (unsatisfied want x).card≤q+D*u := by
  classical
  let P := A.image part
  let miss := univ.filter (fun o : Occ C => Sum.inl o∉P)
  let absent := univ.filter (fun c : C => Sum.inr c∉P)
  let bad := miss.image varOf
  let danger := univ.filter (fun o => varOf o∈bad)
  have finiteParts : miss.disjSum absent=Pᶜ := by
    ext p
    cases p <;> simp [miss,absent]
  have count : A.card+miss.card+absent.card=4*Fintype.card C := by
    have sz := congrArg Finset.card finiteParts
    rw [card_disjSum,card_compl,show P.card=A.card from card_image_of_injOn (part_inj T want ok)] at sz
    have le := stable_bound T want ok
    simp only [Part,Occ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at sz le
    omega
  let x (o : Occ C) := decide (varOf o∉bad ∧ Sum.inl (o,true)∈A)
  have goodChoice (o : Occ C) (good : varOf o∉bad) : Sum.inl (o,x o)∈A := by
    by_cases yes : Sum.inl (o,true)∈A
    · simpa [x,good,yes] using yes
    · have live : Sum.inl o∈P := by
        by_contra h
        exact good (mem_image_of_mem _ (show o∈miss by simp [miss,h]))
      obtain ⟨(⟨p,b⟩|p),mem,e⟩ := mem_image.mp live
      · have eq : p=o := Sum.inl.inj e
        subst p
        cases b
        · simpa [x,good,yes] using mem
        · exact (yes mem).elim
      · cases e
  have forward (o : Occ C) (truth : x o=true) : x (T o)=true := by
    have good : varOf o∉bad := ((of_decide_eq_true truth) : varOf o∉bad ∧ _).1
    have here := goodChoice o good
    have there := goodChoice (T o) (by simpa only [stays] using good)
    by_contra opp
    exact ok _ here _ there ((adj_var_var T want ..).mpr
      ⟨by rw [truth]; exact Ne.symm opp,Or.inr (Or.inl ⟨truth,rfl⟩)⟩)
  have lost : unsatisfied want x⊆absent∪danger.image Prod.fst := by
    intro c hc
    by_cases out : c∈absent
    · exact mem_union_left _ out
    · have listed : Sum.inr c∈P := by simpa [absent] using out
      obtain ⟨(⟨o,b⟩|⟨j,i⟩),mem,e⟩ := mem_image.mp listed
      · cases e
      · have eq : j=c := Sum.inr.inj e
        subst j
        have falseLit := (mem_filter.mp hc).2 i
        have badVar : varOf (c,i)∈bad := by
          by_contra good
          exact ok _ (goodChoice (c,i) good) _ mem ((adj_var_clause T want ..).mpr ⟨rfl,falseLit⟩)
        exact mem_union_right _ (mem_image.mpr ⟨(c,i),mem_filter.mpr ⟨mem_univ _,badVar⟩,rfl⟩)
  have dangerSize : danger.card≤D*miss.card := calc
    _ = ∑ i∈bad, (danger.filter (fun o => varOf o=i)).card :=
      card_eq_sum_card_fiberwise (fun _ h => (mem_filter.mp h).2)
    _ ≤ ∑ _i∈bad, D := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (bound i)
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    _ = D*bad.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ card_image_le
  refine ⟨x,miss.card,absent.card,boolean_invariant T x forward,count,?_⟩
  have upper := (card_le_card lost).trans (card_union_le ..)
  have im : (danger.image Prod.fst).card≤danger.card := card_image_le
  omega

theorem defect_bound {A : Finset (Vertex C)} (ok : Stable T want A)
    (varOf : Occ C → I) (stays : ∀ o, varOf (T o)=varOf o) {D D₀ : ℕ} (pos : 0<D)
    (bound : ∀ i, (univ.filter (fun o => varOf o=i)).card≤D)
    (far : ∀ x : Occ C → Bool, (∀ o, x (T o)=x o) → D₀≤(unsatisfied want x).card) :
    D₀≤D*(4*Fintype.card C-A.card) := by
  obtain ⟨x,u,q,hx,sz,err⟩ := rounding T want ok varOf stays D bound
  have low := (far x hx).trans err
  have defeq : 4*Fintype.card C-A.card=u+q := by omega
  rw [defeq,Nat.mul_add]
  have qp : q≤D*q := by simpa using (Nat.mul_le_mul_right q pos)
  omega

end SubcubicSatClique
