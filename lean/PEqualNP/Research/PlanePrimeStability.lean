import PEqualNP.Research.PlaneNestedBound

/-! # Transferring a finite-geometric stability theorem to a circuit lower bound

The hypothesis `PrimeStability` is the integer implication of Theorem 2.4 of
T. Szőnyi and Z. Weiner, *A stability theorem for lines in Galois planes of
prime order*, Des. Codes Cryptogr. 62 (2012), 103–108. That published theorem
supplies the geometric hypothesis on PG(2,p) and its dual. The transfer to
binary monotone circuits below is independently kernel checked.
-/

namespace PlaneAnchorCounting.Plane
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open Finset InnerAndRestriction
open scoped Classical
variable {N q : ℕ} (D : Plane N (q+1))

/-- A zero-secant is a line disjoint from the point set. -/
def zeroSecants (A : Finset (Fin N)) := N-(D.covered A).card

/-- Integer parameters suffice in the published real-parameter stability theorem. -/
def PrimeStability : Prop := ∀ (A : Finset (Fin N)) (g : ℕ), 0<g → 2*(A.card+g)≤3*(q+1) →
  9*D.zeroSecants A<2*(g+1)^2 → ∃ l, q*(q+1)≤(q+1)*D.load A l+2*D.zeroSecants A

private theorem zero_lower (stable : D.PrimeStability) {A : Finset (Fin N)}
    (cap : D.capped A (q/2)) {g : ℕ} (gq : g≤q) (margin : 2*(A.card+g)≤3*q) :
    2*g^2≤9*D.zeroSecants A := by
  by_contra! small
  have gp : 0<g := by by_contra! hg; simp [Nat.eq_zero_of_le_zero hg] at small
  obtain ⟨l,large⟩ := stable A g gp (by omega) (by nlinarith)
  have half : 2*D.load A l≤q := by have := cap l; omega
  have prod := Nat.mul_le_mul_right (q+1) half
  have sq := Nat.mul_self_le_mul_self gq
  nlinarith

private theorem at_most_sixteen (A : Finset (Fin N)) (q0 : 128≤q) (small : 2*A.card≤3*q) :
    (D.heavy A (q/2)).card≤16 := by
  let r := q/2
  change (D.heavy A r).card≤16
  have left : 3*q≤8*r := by dsimp [r]; omega
  have right : 3*q≤8*(r-1) := by dsimp [r]; omega
  have large := Nat.mul_le_mul left right
  have sq := Nat.mul_self_le_mul_self small
  have count := D.heavy_count A r
  have less := Nat.mul_le_mul_left A.card (Nat.sub_le A.card 1)
  by_contra! many
  have largeCount := Nat.mul_le_mul_right (r*(r-1)) (show 17≤(D.heavy A r).card by omega)
  nlinarith [Nat.mul_le_mul q0 q0]

private theorem stability_edges (stable : D.PrimeStability) (q0 : 128≤q) {A B : Finset (Fin N)}
    (cap : D.capped A (q/2)) (ord : B.card≤A.card) {g : ℕ} (gq : g≤q)
    (margin : 2*(A.card+B.card+g)≤3*q) :
    q*g^2≤36*(D.remainingEdges A B (q/2)).card+81*q^2 := by
  let v := (D.freeLines A B (q/2)).card
  let h := (D.heavy A (q/2)).card
  let k := (D.dual.heavy B (q/2)).card
  have hc : h≤16 := D.at_most_sixteen A q0 (by omega)
  have kc : k≤16 := D.dual.at_most_sixteen B q0 (by omega)
  have zero := D.zero_lower stable cap gq (by omega)
  have loss := D.free_line_count A B (q/2)
  change N≤v+B.card+(D.covered A).card+(q+1)*k at loss
  have cmax : (D.covered A).card≤N := by simpa only [Fintype.card_fin] using (D.covered A).card_le_univ
  have dk := Nat.mul_le_mul_left (q+1) kc
  have drop : D.zeroSecants A≤v+18*q := by unfold zeroSecants; omega
  have edges := D.remaining_lower A B (q/2) (by omega)
  change v*(q+1-B.card-h)≤_ at edges
  have deg : q≤8*(q+1-B.card-h) := by omega
  have remaining := Nat.mul_le_mul_left v deg
  have missed := Nat.mul_le_mul_left q drop
  have bound := Nat.mul_le_mul_left q zero
  nlinarith

/-- If `g` is the gate-count margin below 3q/2, the residual circuit carries a
quadratic penalty in `g`. The two geometric hypotheses hold in PG(2,p). -/
theorem prime_nested_tradeoff [DecidableRel D.graph.Adj] (stable : D.PrimeStability)
    (dual : D.dual.PrimeStability) (C : Circuit) (ao : IsAO2 (N+N) C)
    (truth : circuitFun (N+N) C=graphFun D.graph ∅) (q0 : 128≤q) {g : ℕ}
    (gq : g≤q) (margin : 2*(nested N C+g)≤3*q) :
    q*g^2+36*nested N C≤36*C.size+81*q^2 := by
  obtain ⟨A,B,pc,lc,small,budget⟩ := D.circuit_residual C ao truth (q/2) (by omega)
  change A.card+B.card≤nested N C at small
  change _+nested N C≤C.size at budget
  by_cases ord : B.card≤A.card
  · have bound := D.stability_edges stable q0 pc ord gq (by omega)
    omega
  · have bound := D.dual.stability_edges dual q0 lc (by omega : A.card≤B.card) gq (by omega)
    have transfer := D.dual_remaining A B (q/2)
    omega

theorem prime_linear_margin [DecidableRel D.graph.Adj] (stable : D.PrimeStability)
    (dual : D.dual.PrimeStability) (C : Circuit) (ao : IsAO2 (N+N) C)
    (truth : circuitFun (N+N) C=graphFun D.graph ∅) (q0 : 128≤q) {g c : ℕ}
    (size : C.size≤c*q^2) (gq : g≤q) (margin : 2*(nested N C+g)≤3*q) :
    g^2≤(36*c+81)*q := by
  have bound := D.prime_nested_tradeoff stable dual C ao truth q0 gq margin
  exact Nat.le_of_mul_le_mul_left (show q*g^2≤q*((36*c+81)*q) by nlinarith) (by omega)

end PlaneAnchorCounting.Plane
