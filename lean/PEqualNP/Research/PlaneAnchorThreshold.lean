import PEqualNP.Research.PlaneAnchorCounting

/-! # The square-root threshold for concentrated projective-plane anchors

An elementary collision count forces many surviving incidences if at most
q + sqrt(q)/256 anchors are chosen and no line or pencil contains more than
four times the square-root scale of them. -/

namespace PlaneAnchorCounting
open Finset
open scoped Classical

private theorem threshold_real (q t a b h k u v s : ℝ) (q0 : 16 ≤ q) (t0 : 1 ≤ t) (tq : t ≤ q)
    (low : q ≤ t^2) (high : t^2 ≤ 2*q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h0 : 0 ≤ h) (k0 : 0 ≤ k) (v0 : 0 ≤ v)
    (large : b ≤ a) (few : 256*(a+b) ≤ 256*q+t)
    (ha : h*((4*t+1)*(4*t)) ≤ a*(a-1)) (kb : k*((4*t+1)*(4*t)) ≤ b*(b-1))
    (excess : 0 ≤ (q+1)*a-u) (collisions : a*(a-1) ≤ (4*t+1)*((q+1)*a-u))
    (lines : q^2+q+1 ≤ v+b+u+(q+1)*k) (edges : v*(q+1-b-h) ≤ s) :
    q^2*t ≤ 1024*s := by
  have qpos : 0<q := by linarith
  have tpos : 0<t := by linarith
  have smallA : a ≤ 2*q := by linarith
  have smallB : b ≤ 9*q/16 := by linarith
  have bq : b ≤ q := by linarith
  have ach : 16*q*h  ≤  a*a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) h0,mul_nonneg tpos.le h0]
  have bch : 16*q*k  ≤  b*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) k0,mul_nonneg tpos.le k0]
  have ph : h ≤ q/4 := by
    apply le_of_mul_le_mul_left (a:=q) _ qpos
    nlinarith [mul_self_le_mul_self a0 smallA]
  have lk : k ≤ b/16 := by
    apply le_of_mul_le_mul_left (a:=q) _ qpos
    nlinarith [mul_le_mul_of_nonneg_left bq b0]
  have pencilLoss : (q+1)*k ≤ q*b/8 := by
    calc
      _  ≤  (2*q)*(b/16) := mul_le_mul (by linarith) lk k0 (by positivity)
      _ = _ := by ring
  have degree : q/8 ≤ q+1-b-h := by linarith
  have qt : q*t ≤ q*q := mul_le_mul_of_nonneg_left tq qpos.le
  have live : q*t/128 ≤ v := by
    by_cases largeA : q/2 ≤ a
    · have aSq : q^2/5 ≤ a*(a-1) := by
        have ha1 : 7*q/16  ≤  a-1 := by linarith
        nlinarith [mul_le_mul largeA ha1 (by positivity : 0 ≤ 7*q/16) a0,sq_nonneg q]
      have deficit : q*t/50  ≤  (q+1)*a-u := by
        apply le_of_mul_le_mul_left (a:=t) _ tpos
        nlinarith [mul_le_mul_of_nonneg_left high qpos.le,
          mul_le_mul_of_nonneg_right (show 4*t+1 ≤ 5*t by linarith) excess]
      have ab : (q+1)*(a+b-q) ≤ q*t/128 := calc
        _  ≤  (q+1)*(t/256) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _  ≤  (2*q)*(t/256) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
      nlinarith [mul_nonneg qpos.le b0,mul_nonneg qpos.le tpos.le]
    · have au : (q+1)*a  ≤  (q+1)*(q/2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have bu : q*b  ≤  q*(q/2) := mul_le_mul_of_nonneg_left (by linarith) qpos.le
      nlinarith [sq_nonneg q]
  have product := mul_le_mul live degree (by positivity : 0 ≤ q/8) v0
  nlinarith

namespace Plane
variable {N q : ℕ} (D : Plane N (q+1))

theorem threshold {t : ℕ} (q0 : 16 ≤ q) (t0 : 1 ≤ t) (tq : t ≤ q) (low : q ≤ t^2) (high : t^2 ≤ 2*q)
    (order : N=q^2+q+1) (A B : Finset (Fin N)) (large : B.card ≤ A.card)
    (few : 256*(A.card+B.card) ≤ 256*q+t) (cap : D.capped A (4*t+1)) :
    q^2*t ≤ 1024*(D.remainingEdges A B (4*t+1)).card := by
  classical
  let r := 4*t+1
  let h := (D.heavy A r).card
  let k := (D.dual.heavy B r).card
  let u := (D.covered A).card
  let v := (D.freeLines A B r).card
  let s := (D.remainingEdges A B r).card
  have total := D.total_excess A
  have au : u ≤ A.card*(q+1) := by dsimp only [u]; omega
  have col : A.card*(A.card-1) ≤ r*(A.card*(q+1)-u) := D.incidence_loss A cap
  have ha : h*((4*t+1)*(4*t)) ≤ A.card*(A.card-1) := by simpa [h,r] using D.heavy_count A r
  have kb : k*((4*t+1)*(4*t)) ≤ B.card*(B.card-1) := by simpa [k,r] using D.dual.heavy_count B r
  have ln : q^2+q+1 ≤ v+B.card+u+(q+1)*k := order ▸ D.free_line_count A B r
  have ec : v*(q+1-B.card-h) ≤ s := D.remaining_lower A B r (by dsimp [r]; omega)
  have fm (z : ℕ) : (↑(z*(z-1)) : ℝ)=(z : ℝ)*(z-1) := by
    cases z with
    | zero => simp
    | succ z => push_cast; ring
  have ccol : (A.card : ℝ)*(A.card-1) ≤ (4*(t:ℝ)+1)*(((q:ℝ)+1)*A.card-u) := by
    have lifted : (↑(A.card*(A.card-1)) : ℝ) ≤ ↑(r*(A.card*(q+1)-u)) := by exact_mod_cast col
    rw [fm,Nat.cast_mul,Nat.cast_sub au] at lifted
    push_cast [r] at lifted
    nlinarith
  have castHeavy (w z : ℕ) (hyp : w*((4*t+1)*(4*t)) ≤ z*(z-1)) :
      (w:ℝ)*((4*(t:ℝ)+1)*(4*t)) ≤ (z:ℝ)*(z-1) := by
    have lifted : (↑(w*((4*t+1)*(4*t))) : ℝ) ≤ ↑(z*(z-1)) := by exact_mod_cast hyp
    rw [fm] at lifted; push_cast at lifted; exact lifted
  have re : (v:ℝ)*((q:ℝ)+1-B.card-h) ≤ s := by
    have larger : ((q:ℝ)+1-B.card-h)  ≤  ↑(q+1-B.card-h) := by
      exact_mod_cast (show (q:ℤ)+1-B.card-h ≤ ↑(q+1-B.card-h) by omega)
    exact (mul_le_mul_of_nonneg_left larger (by positivity)).trans (by exact_mod_cast ec)
  have result := threshold_real q t A.card B.card h k u v s (by exact_mod_cast q0) (by exact_mod_cast t0)
    (by exact_mod_cast tq) (by exact_mod_cast low) (by exact_mod_cast high) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast large) (by exact_mod_cast few)
    (castHeavy h A.card ha) (castHeavy k B.card kb) (by
      have z : (u:ℝ) ≤ A.card*((q:ℝ)+1) := by exact_mod_cast au
      nlinarith)
    ccol (by exact_mod_cast ln) re
  exact_mod_cast result

end Plane
end PlaneAnchorCounting
