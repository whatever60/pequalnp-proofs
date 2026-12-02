module

public import Mathlib

/-! # A subcubic conflict graph for an occurrence-based 3-CNF

The permutation cycles through the occurrences of each variable. A target
value at each occurrence specifies the sign of the literal. An independent
set can select one state per occurrence and one witness per clause. It can
saturate every such part precisely when the original formula is satisfiable.
-/

public section

namespace SubcubicSatClique
open Finset SimpleGraph
open scoped Classical
variable {C : Type*}
abbrev Occ (C : Type*) := C × Fin 3
abbrev Vertex (C : Type*) := (Occ C × Bool) ⊕ Occ C
abbrev Part (C : Type*) := Occ C ⊕ C
@[expose] def part : Vertex C → Part C
  | .inl (o,_) => .inl o
  | .inr o => .inr o.1

variable (T : Equiv.Perm (Occ C)) (want : Occ C → Bool)

/-- A satisfying assignment is constant along each variable cycle and
realizes the requested sign at some occurrence of each clause. -/
@[expose] def Sat := ∃ x : Occ C → Bool, (∀ o, x (T o)=x o) ∧ ∀ c, ∃ i, x (c,i)=want (c,i)

def Conflicts : Vertex C → Vertex C → Prop
  | .inl (o,b), .inl (p,a) =>
    b≠a ∧ (o=p ∨ (b=true ∧ T o=p) ∨ (a=true ∧ T p=o))
  | .inr o, .inr p => o.1=p.1 ∧ o.2≠p.2
  | .inl (o,b), .inr p => o=p ∧ b≠want p
  | .inr p, .inl (o,b) => o=p ∧ b≠want p

def graph : SimpleGraph (Vertex C) where
  Adj := Conflicts T want
  symm := ⟨by
    rintro (⟨o,b⟩|o) (⟨p,a⟩|p) h
    · change _ ∧ (_ ∨ _ ∨ _) at h ⊢
      exact ⟨h.1.symm,h.2.elim (fun e => Or.inl e.symm) (fun g => Or.inr g.symm)⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by rintro (⟨o,b⟩|o) h; exact h.1 rfl; exact h.2 rfl⟩

@[simp] theorem adj_var_var (o p : Occ C) (b a : Bool) :
    (graph T want).Adj (.inl (o,b)) (.inl (p,a)) ↔
      b≠a ∧ (o=p ∨ (b=true ∧ T o=p) ∨ (a=true ∧ T p=o)) := Iff.rfl

@[simp] theorem adj_var_clause (o p : Occ C) (b : Bool) :
    (graph T want).Adj (.inl (o,b)) (.inr p) ↔ o=p ∧ b≠want p := Iff.rfl

@[simp] theorem adj_clause_var (o p : Occ C) (b : Bool) :
    (graph T want).Adj (.inr p) (.inl (o,b)) ↔ o=p ∧ b≠want p := Iff.rfl

@[simp] theorem adj_clause_clause (o p : Occ C) :
    (graph T want).Adj (.inr o) (.inr p) ↔ o.1=p.1 ∧ o.2≠p.2 := Iff.rfl

@[expose] def Stable (A : Finset (Vertex C)) := ∀ u∈A, ∀ v∈A, ¬(graph T want).Adj u v

theorem stable_iff_clique (A : Finset (Vertex C)) :
    Stable T want A ↔ (graph T want)ᶜ.IsClique (A : Set (Vertex C)) := by
  constructor
  · intro h u hu v hv ne
    exact ⟨ne,h u hu v hv⟩
  · intro h u hu v hv adj
    exact (h hu hv adj.ne).2 adj

theorem part_inj {A : Finset (Vertex C)} (ok : Stable T want A) :
    Set.InjOn part (A : Set (Vertex C)) := by
  rintro (⟨o,b⟩|o) hu (⟨p,a⟩|p) hv eq
  · have op : o=p := Sum.inl.inj eq
    subst p
    by_cases ba : b=a
    · rw [ba]
    · exact (ok _ hu _ hv ⟨ba,Or.inl rfl⟩).elim
  · cases eq
  · cases eq
  · have same : o.1=p.1 := Sum.inr.inj eq
    by_cases i : o.2=p.2
    · exact congrArg Sum.inr (Prod.ext same i)
    · exact (ok _ hu _ hv ⟨same,i⟩).elim

variable [Fintype C]

theorem stable_bound {A : Finset (Vertex C)} (ok : Stable T want A) :
    A.card≤Fintype.card (Occ C)+Fintype.card C := by
  classical
  have bound := card_le_univ (A.image part)
  rwa [card_image_of_injOn (part_inj T want ok),Fintype.card_sum] at bound

/-- A forward-closed subset of a finite permutation is also backward closed. -/
theorem boolean_invariant {O : Type*} [Fintype O] (P : Equiv.Perm O) (x : O → Bool)
    (forward : ∀ o, x o=true → x (P o)=true) : ∀ o, x (P o)=x o := by
  classical
  let A := univ.filter fun o => x o=true
  have memA (o : O) : o∈A ↔ x o=true := by simp [A]
  have sub : A.image P⊆A := by
    intro o ho
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ho
    exact (memA _).mpr (forward p ((memA _).mp hp))
  have equal : A.image P=A := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ P.injective])
  intro o
  by_cases f : x o=true
  · rw [f, forward o f]
  · have g : x (P o)≠true := by
      intro yes
      have pin : P o∈A.image P := equal.symm ▸ (memA _).mpr yes
      obtain ⟨u,hu,e⟩ := mem_image.mp pin
      exact f (P.injective e ▸ (memA _).mp hu)
    cases h₁ : x (P o) <;> cases h₂ : x o <;> simp_all

/-- State restrictions can be imposed by input-controlled conflicts with
anchors forced into every saturating independent set. -/
theorem constrained_saturation_iff (allowed : Occ C → Bool → Prop) :
    (∃ A : Finset (Vertex C), A.card=Fintype.card (Occ C)+Fintype.card C ∧ Stable T want A ∧
      ∀ o b, Sum.inl (o,b)∈A → allowed o b) ↔
      ∃ x : Occ C → Bool, (∀ o, x (T o)=x o) ∧
        (∀ c, ∃ i, x (c,i)=want (c,i)) ∧ ∀ o, allowed o (x o) := by
  classical
  constructor
  · rintro ⟨A,size,ok,allow⟩
    have all : A.image part=univ := eq_univ_of_card _ (by
      rw [card_image_of_injOn (part_inj T want ok),size,Fintype.card_sum])
    have anyPart (p : Part C) : ∃ u∈A, part u=p :=
      mem_image.mp (all.symm ▸ mem_univ p)
    have allVar (o : Occ C) : ∃ b : Bool, Sum.inl (o,b)∈A := by
      obtain ⟨(⟨p,b⟩|p),mem,e⟩ := anyPart (.inl o)
      · exact ⟨b,Sum.inl.inj e ▸ mem⟩
      · cases e
    choose x chosen using allVar
    refine ⟨x,boolean_invariant T x (fun o truth => ?_),fun c => ?_,fun o => allow o _ (chosen o)⟩
    · by_contra opposite
      exact ok _ (chosen o) _ (chosen (T o)) ⟨by rw [truth]; exact Ne.symm opposite,Or.inr (Or.inl ⟨truth,rfl⟩)⟩
    · obtain ⟨(⟨o,b⟩|⟨j,i⟩),mem,e⟩ := anyPart (.inr c)
      · cases e
      · have eq : j=c := Sum.inr.inj e
        subst j
        refine ⟨i,?_⟩
        by_contra opposite
        exact ok _ (chosen (c,i)) _ mem ⟨rfl,opposite⟩
  · rintro ⟨x,inv,sat,allow⟩
    choose lit yes using sat
    let pick : Part C → Vertex C := Sum.elim (fun o => .inl (o,x o)) (fun c => .inr (c,lit c))
    have back (p : Part C) : part (pick p)=p := by cases p <;> rfl
    have inj : Function.Injective pick := fun p q e => (back p).symm.trans ((congrArg part e).trans (back q))
    refine ⟨univ.image pick,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_sum],?_,?_⟩
    swap
    · intro o b mem
      obtain ⟨p,_,eq⟩ := mem_image.mp mem
      cases p with
      | inl q =>
        change Sum.inl (q,x q)=Sum.inl (o,b) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj eq)
        exact allow q
      | inr c => cases eq
    intro u hu v hv adj
    obtain ⟨(o|c),_,rfl⟩ := mem_image.mp hu <;> obtain ⟨(p|j),_,rfl⟩ := mem_image.mp hv
    · change x o≠x p ∧ _ at adj
      rcases adj.2 with eq|⟨_,eq⟩|⟨_,eq⟩
      · exact adj.1 (congrArg x eq)
      · exact adj.1 ((inv o).symm.trans (congrArg x eq))
      · exact adj.1 (((inv p).symm.trans (congrArg x eq)).symm)
    · have eq : o=(j,lit j) := adj.1
      exact adj.2 ((congrArg x eq).trans (yes j))
    · have eq : p=(c,lit c) := adj.1
      exact adj.2 ((congrArg x eq).trans (yes c))
    · exact adj.2 (congrArg lit adj.1)

theorem saturation_iff :
    (∃ A : Finset (Vertex C), A.card=Fintype.card (Occ C)+Fintype.card C ∧ Stable T want A) ↔
      Sat T want := by
  simpa [Sat] using constrained_saturation_iff T want (fun _ _ => True)

theorem half_core_clique :
    (∃ A : Finset (Vertex C), A.card=4*Fintype.card C ∧
      (graph T want)ᶜ.IsClique (A : Set (Vertex C))) ↔ Sat T want := by
  have count : Fintype.card (Occ C)+Fintype.card C=4*Fintype.card C := by
    simp only [Fintype.card_prod,Fintype.card_fin]; omega
  simpa only [count,stable_iff_clique] using saturation_iff T want

end SubcubicSatClique
