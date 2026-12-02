import PEqualNP.Research.PlaneAnchorThreshold
import PEqualNP.Research.PlaneCircuitRestriction

/-! # A projective-plane circuit lower bound beyond the linear anchor threshold

Let `j` be the number of AND gates with a positive-length path to another AND.
Every binary monotone circuit computing projective incidence with at most
`q + sqrt q / 256` such gates has size of order at least `q^(5/2)`.
The conclusion includes all the `j` eliminated gates as an additional charge.
-/

namespace PlaneAnchorCounting.Plane
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open Finset InnerAndRestriction
open scoped Classical
variable {N q : ℕ} (D : Plane N (q+1)) [DecidableRel D.graph.Adj]

noncomputable abbrev nested (N : ℕ) (C : Circuit) := (innerAnds (N+N) C C.gates.length).card

theorem incidence_truth (C : Circuit) (truth : ∀ x : Vertex N → Bool,
    circuitFun (N+N) C x=true ↔ ∃ p l, p∈D.line l ∧ x (point p)=true ∧ x (label l)=true) :
    circuitFun (N+N) C=graphFun D.graph ∅ := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [truth,FoldProg.graphFun_empty]
  constructor
  · rintro ⟨p,l,e,u,v⟩
    exact ⟨point p,label l,(D.point_line ..).mpr e,u,v⟩
  · rintro ⟨v,w,e,one,two⟩
    rcases splitVertex v with ⟨p,rfl⟩ | ⟨l,rfl⟩ <;> rcases splitVertex w with ⟨k,rfl⟩ | ⟨h,rfl⟩
    · exact (D.point_point _ _ e).elim
    · exact ⟨p,h,(D.point_line ..).mp e,one,two⟩
    · exact ⟨k,l,(D.line_point ..).mp e,two,one⟩
    · exact (D.line_line _ _ e).elim

theorem square_root_gate_bound (C : Circuit) (ao : IsAO2 (N+N) C)
    (truth : circuitFun (N+N) C=graphFun D.graph ∅) (order : N=q^2+q+1) {t : ℕ}
    (q0 : 16≤q) (t0 : 1≤t) (tq : t≤q) (low : q≤t^2) (high : t^2≤2*q)
    (few : 256*nested N C≤256*q+t) : q^2*t+1024*nested N C≤1024*C.size := by
  obtain ⟨A,B,pc,lc,small,budget⟩ := D.circuit_residual C ao truth (4*t+1) (by omega)
  change A.card+B.card≤nested N C at small
  change _+nested N C≤C.size at budget
  by_cases ord : B.card≤A.card
  · have bound := D.threshold q0 t0 tq low high order A B ord (by omega) pc
    omega
  · have bound := D.dual.threshold q0 t0 tq low high order B A (by omega) (by omega) lc
    have transfer := D.dual_remaining A B (4*t+1)
    omega

/-- `sqrt q + 1` is a convenient integral scale for every q, including squares. -/
theorem canonical_square_root (C : Circuit) (ao : IsAO2 (N+N) C)
    (truth : circuitFun (N+N) C=graphFun D.graph ∅) (order : N=q^2+q+1) (q0 : 16≤q)
    (few : 256*nested N C≤256*q+q.sqrt+1) :
    q^2*(q.sqrt+1)+1024*nested N C≤1024*C.size := by
  have root : 4≤q.sqrt := Nat.le_sqrt'.mpr (by omega)
  have sq := Nat.sqrt_le' q
  have high : (q.sqrt+1)^2≤2*q := by nlinarith [Nat.mul_self_le_mul_self root,Nat.mul_le_mul_left q.sqrt root]
  exact D.square_root_gate_bound C ao truth order q0 (by omega) (Nat.sqrt_lt_self (by omega))
    (Nat.lt_succ_sqrt' q).le high (by omega)

theorem many_dirty_in_top_form (C : Circuit) (ao : IsAO2 (N+N) C)
    (truth : circuitFun (N+N) C=graphFun D.graph ∅) (order : N=q^2+q+1) (q0 : 16≤q)
    (normal : TopForm D.graph C) (small : 1024*C.size<q^2*(q.sqrt+1)) :
    256*q+q.sqrt+1<256*(junk D.graph C).card := by
  have inclusion := card_le_card (inner_subset_junk D.graph normal)
  change nested N C≤_ at inclusion
  by_contra! bad
  have bound := D.canonical_square_root C ao truth order q0 (by omega)
  omega

end PlaneAnchorCounting.Plane
