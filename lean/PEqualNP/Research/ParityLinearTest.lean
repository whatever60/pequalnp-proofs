module

public import PEqualNP.Research.ParityLabelGraph

/-! # Recovering a section by linear algebra over the field of two elements

An odd affine combination of the four local states gives another local
state. Gluing the port marginals is therefore an exact linear feasibility
test on these named blocks. The paper recovers the blocks canonically from
the unlabelled conflict graph.
-/

public section

namespace ParityLabelGraph
open Finset
open scoped Classical
variable {V E : Type*} (R : Rows V E) (b : V → Bit)

def marginal (l : V → State → Bit) (v : V) (p : Port) :=
  ∑ a, l v a * read (b v) a p

def LinearConditions (l : V → State → Bit) := (∀ v, ∑ a, l v a=1) ∧
  ∀ v p w q, R.edge v p=R.edge w q → marginal b l v p=marginal b l w q

theorem marginals_charge (l : V → State → Bit) (norm : ∀ v, ∑ a, l v a=1) (v : V) :
    ∑ p, marginal b l v p=b v := by
  unfold marginal
  rw [sum_comm]
  simp only [←mul_sum,read_sum,←sum_mul,norm,one_mul]

theorem section_iff_linear : (∃ s, compatibleSection R b s) ↔ ∃ l, LinearConditions R b l := by
  classical
  constructor
  · rintro ⟨s,ok⟩
    let l (v : V) (a : State) : Bit := if a=s v then 1 else 0
    have marg (v : V) (p : Port) : marginal b l v p=read (b v) (s v) p := by
      simp [marginal,l,ite_mul]
    exact ⟨l,fun _ => by simp [l],fun v p w q eq => by rw [marg,marg,ok v p w q eq]⟩
  · rintro ⟨l,norm,glue⟩
    let s (v : V) : State := (marginal b l v 0,marginal b l v 1)
    have yes (v : V) (p : Port) : read (b v) (s v) p=marginal b l v p := by
      rw [←marginals_charge b l norm v]
      exact read_complete (marginal b l v) p
    exact ⟨s,fun v p w q eq => (yes v p).trans ((glue v p w q eq).trans (yes w q).symm)⟩

theorem clique_iff_linear [Fintype V] :
    (∃ A : Finset (V × State), A.card=Fintype.card V ∧
      (graph R b)ᶜ.IsClique (A : Set (V × State))) ↔ ∃ l, LinearConditions R b l :=
  (clique_iff_soluble R b).trans ((section_iff_soluble R b).symm.trans (section_iff_linear R b))

theorem one_common_port (b : Bit) (a z : State) (ne : a≠z) :
    (univ.filter (fun p : Port => read b a p=read b z p)).card=1 := by decide +revert

end ParityLabelGraph
