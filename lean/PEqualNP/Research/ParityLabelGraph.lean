module

public import Mathlib

/-! # The local-assignment graph for a cubic parity system

Each vertex has four possible local sign assignments. A full independent set
chooses a compatible assignment at every vertex. Local changes of states by
one global edge signing preserve every tested pair on the chosen base sites.
-/

public section

namespace ParityLabelGraph
open Finset SimpleGraph
open scoped Classical
abbrev Bit := ZMod 2
abbrev State := Bit × Bit
abbrev Port := Fin 3
variable {V E : Type*}

@[expose] def read (b : Bit) (a : State) : Port → Bit := ![a.1,a.2,b-a.1-a.2]

@[simp] theorem read_sum (b : Bit) (a : State) : (∑ i, read b a i)=b := by
  simp [read,Fin.sum_univ_succ]

@[simp] theorem card_states : Fintype.card State=4 := by decide

theorem two_states (b z : Bit) (i : Port) :
    (univ.filter (fun a : State => read b a i≠z)).card=2 := by decide +revert

theorem read_complete (f : Port → Bit) (i : Port) :
    read (∑ j, f j) (f 0,f 1) i=f i := by
  fin_cases i <;> simp [read,Fin.sum_univ_succ]

structure Rows (V E : Type*) where
  edge : V → Port → E
  distinct : ∀ v, Function.Injective (edge v)

variable (R : Rows V E) (b : V → Bit)

@[expose] def charge (A : E → Bit) (v : V) : Bit := ∑ p, A (R.edge v p)

def disagreement (u v : V × State) := ∃ i j : Port,
  R.edge u.1 i=R.edge v.1 j ∧ read (b u.1) u.2 i≠read (b v.1) v.2 j

def graph : SimpleGraph (V × State) where
  Adj u v := (u.1=v.1 ∧ u.2≠v.2) ∨ (u.1≠v.1 ∧ disagreement R b u v)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm,h.2.symm⟩) (fun ⟨ne,i,j,e,d⟩ =>
    Or.inr ⟨ne.symm,j,i,e.symm,d.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun same => same.2 rfl) (fun diff => diff.1 rfl)⟩

@[simp] theorem graph_same (u : V) (a z : State) :
    (graph R b).Adj (u,a) (u,z) ↔ a≠z := by simp [graph]

theorem graph_diff {u v : V} (ne : u≠v) (a z : State) :
    (graph R b).Adj (u,a) (v,z) ↔ ∃ i j, R.edge u i=R.edge v j ∧ read (b u) a i≠read (b v) z j := by
  simp [graph,ne,disagreement]

@[expose] def compatibleSection (s : V → State) := ∀ v p w q, R.edge v p=R.edge w q →
  read (b v) (s v) p=read (b w) (s w) q

theorem section_iff_soluble :
    (∃ s, compatibleSection R b s) ↔ ∃ z : E → Bit, ∀ v, charge R z v=b v := by
  classical
  constructor
  · rintro ⟨s,ok⟩
    let loc (e : E) := {i : V × Port // R.edge i.1 i.2=e}
    let z (e : E) := if h : Nonempty (loc e) then
      read (b h.some.val.1) (s h.some.val.1) h.some.val.2 else 0
    have val (v : V) (p : Port) : z (R.edge v p)=read (b v) (s v) p := by
      have h : Nonempty (loc (R.edge v p)) := ⟨⟨(v,p),rfl⟩⟩
      simp only [z,dite_eq_left h]
      exact ok _ _ _ _ h.some.2
    exact ⟨z,fun v => by simp [charge,val]⟩
  · rintro ⟨z,ok⟩
    let s (v : V) : State := (z (R.edge v 0),z (R.edge v 1))
    have val (v : V) (i : Port) : read (b v) (s v) i=z (R.edge v i) := by
      rw [←ok v]; exact read_complete (fun j => z (R.edge v j)) i
    exact ⟨s,fun v p w q eq => (val v p).trans ((congrArg z eq).trans (val w q).symm)⟩

theorem clique_iff_soluble [Fintype V] :
    (∃ A : Finset (V × State), A.card=Fintype.card V ∧
      (graph R b)ᶜ.IsClique (A : Set (V × State))) ↔ ∃ z : E → Bit, ∀ v, charge R z v=b v := by
  classical
  rw [←section_iff_soluble]
  constructor
  · rintro ⟨A,len,cl⟩
    have inj : Set.InjOn Prod.fst (A : Set (V × State)) := by
      rintro ⟨v,a⟩ hv ⟨w,z⟩ hw eq
      change v=w at eq
      subst w
      by_contra ne
      exact (cl hv hw ne).2 ((graph_same R b ..).mpr (fun h => ne (congrArg (Prod.mk v) h)))
    have all : A.image Prod.fst=univ := eq_univ_of_card _ (by rw [card_image_of_injOn inj,len])
    have every (v : V) : ∃ a, (v,a)∈A := by
      obtain ⟨⟨w,a⟩,mem,e⟩ := mem_image.mp (all.symm ▸ mem_univ v)
      have eq : w=v := e
      exact ⟨a,eq ▸ mem⟩
    choose s chosen using every
    refine ⟨s,fun v p w q eq => ?_⟩
    by_cases vw : v=w
    · subst w; exact congrArg _ (R.distinct v eq)
    · by_contra bad
      exact (cl (chosen v) (chosen w) (fun e => vw (congrArg Prod.fst e))).2
        ((graph_diff R b vw ..).mpr ⟨p,q,eq,bad⟩)
  · rintro ⟨s,ok⟩
    let A := univ.image (fun v : V => (v,s v))
    refine ⟨A,(card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)).trans card_univ,?_⟩
    intro u hu v hv ne
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    have diff : w≠z := fun e => ne (congrArg (fun t => (t,s t)) e)
    refine ⟨ne,fun edge => ?_⟩
    obtain ⟨i,j,eq,d⟩ := (graph_diff R b diff ..).mp edge
    exact d (ok w i z j eq)

@[expose] def offset (A : E → Bit) (v : V) : State := (A (R.edge v 0),A (R.edge v 1))

@[expose] def translate (A : E → Bit) (v : V) : Equiv.Perm State := Equiv.addRight (offset R A v)

@[simp] theorem translate_read (b' : V → Bit) (A : E → Bit) {v : V} (chg : charge R A v=b' v-b v)
    (a : State) (p : Port) : read (b' v) (translate R A v a) p=read (b v) a p + A (R.edge v p) := by
  have total : A (R.edge v 0)+A (R.edge v 1)+A (R.edge v 2)=b' v-b v := by
    simpa [charge,Fin.sum_univ_succ,add_assoc] using chg
  fin_cases p <;> simp [read,translate,offset] <;> linear_combination -total

/-- One common edge signing gives a partial isomorphism on every site where
its charge equals the difference of the two instances. -/
theorem translate_adj (b' : V → Bit) (A : E → Bit) {u v : V}
    (hu : charge R A u=b' u-b u) (hv : charge R A v=b' v-b v) (a z : State) :
    (graph R b').Adj (u,translate R A u a) (v,translate R A v z) ↔ (graph R b).Adj (u,a) (v,z) := by
  by_cases eq : u=v
  · subst v; simp
  · rw [graph_diff R b' eq,graph_diff R b eq]
    constructor
    · rintro ⟨i,j,e,d⟩
      refine ⟨i,j,e,?_⟩
      rw [translate_read R b b' A hu,translate_read R b b' A hv,e] at d
      exact fun same => d (congrArg (fun h => h+A (R.edge v j)) same)
    · rintro ⟨i,j,e,d⟩
      refine ⟨i,j,e,?_⟩
      rw [translate_read R b b' A hu,translate_read R b b' A hv,e]
      exact fun same => d (add_right_cancel same)

end ParityLabelGraph
