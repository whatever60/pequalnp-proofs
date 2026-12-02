module

public import Mathlib

/-! # Positive neighborhood tests near the Turán bound

Closed neighborhood sizes satisfy an exact discrete reciprocal identity.
It bounds the number of large degrees whenever the Caro--Wei test passes.
Intersection and union counts then give disjoint signals for class membership.
-/

public section

namespace TuranDegreeRails
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

def penalty (q a : ℕ) : ℚ := ((a : ℚ)-q)*(a-q-1)/a

theorem reciprocal (q a : ℕ) (ha : 0<a) :
    penalty q a=(q : ℚ)*(q+1)*(1/(a : ℚ))-(2*q+1)+a := by
  have nz : (a : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt ha
  unfold penalty
  field_simp
  ring

theorem penalty_nonneg (q a : ℕ) : 0≤penalty q a := by
  unfold penalty
  apply div_nonneg _ (by positivity)
  by_cases small : a≤q
  · have lo : (a : ℚ)≤q := by exact_mod_cast small
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hi : (q : ℚ)+1≤a := by exact_mod_cast (by omega : q+1≤a)
    exact mul_nonneg (by linarith) (by linarith)

theorem high_penalty (q a : ℕ) (large : 20≤q) (high : 5*q<4*a) :
    (q : ℚ)/25≤penalty q a := by
  have pos : 0<(a : ℚ) := by exact_mod_cast (by omega : 0<a)
  have h : 5*(q : ℚ)<4*a := by exact_mod_cast high
  have l : (20 : ℚ)≤q := by exact_mod_cast large
  unfold penalty
  apply (le_div_iff₀ pos).mpr
  have first : (a : ℚ)/5≤a-q := by linarith
  have second : (q : ℚ)/5≤a-q-1 := by linarith
  have prod := mul_le_mul first second (by positivity : 0≤(q : ℚ)/5) (by linarith : 0≤(a : ℚ)-q)
  nlinarith

/-- The degree sum hypothesis measures edge excess over the balanced
partition. It permits $2Cq$ additional units of degree. -/
theorem total_penalty (q r C : ℕ) (a : V → ℕ) (pos : ∀ v, 0<a v)
    (cw : (∑ v, 1/(a v : ℚ))≤r)
    (degreeSum : (∑ v, (a v : ℚ))+(r : ℚ)*q*(q+1)≤
      (2*(q : ℚ)+1)*Fintype.card V+2*C*q) :
    (∑ v, penalty q (a v))≤2*(C : ℚ)*q := by
  simp_rw [reciprocal q _ (pos _)]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have mult := mul_le_mul_of_nonneg_left cw
    (by positivity : 0≤(q : ℚ)*(q+1))
  nlinarith

theorem few_high (q C : ℕ) (large : 20≤q) (a : V → ℕ)
    (budget : (∑ v, penalty q (a v))≤2*(C : ℚ)*q) :
    (univ.filter (fun v => 5*q<4*a v)).card≤50*C := by
  classical
  let B := univ.filter (fun v => 5*q<4*a v)
  have lower : (B.card : ℚ)*((q : ℚ)/25)≤∑ v∈B, penalty q (a v) := by
    calc
      _ = ∑ _v∈B, (q : ℚ)/25 := by simp
      _ ≤ _ := sum_le_sum (fun v hv => high_penalty q _ large (mem_filter.mp hv).2)
  have inc : (∑ v∈B, penalty q (a v))≤∑ v, penalty q (a v) :=
    sum_le_univ_sum_of_nonneg (fun v => penalty_nonneg q (a v))
  have scaled := (lower.trans inc).trans budget
  have qpos : 0<(q : ℚ) := by exact_mod_cast (by omega : 0<q)
  have h : (B.card : ℚ)≤50*C := by
    apply (le_of_mul_le_mul_right ?_ qpos)
    nlinarith
  exact_mod_cast h

/-- Beyond twice the balanced part size, the penalty pays for a constant
fraction of the entire closed degree. -/
theorem heavy_degree_mass (q C : ℕ) (a : V → ℕ)
    (budget : (∑ v, penalty q (a v))≤2*(C : ℚ)*q) :
    (∑ v∈univ.filter (fun v => 2*(q+1)<a v), a v)≤8*C*q := by
  classical
  let H := univ.filter (fun v => 2*(q+1)<a v)
  have each (v : V) (hv : v∈H) : (a v : ℚ)/4≤penalty q (a v) := by
    have heavy := (mem_filter.mp hv).2
    have high : (2 : ℚ)*(q+1)<a v := by exact_mod_cast heavy
    have pos : 0<(a v : ℚ) := by linarith [show (0 : ℚ)≤q from by positivity]
    unfold penalty
    apply (le_div_iff₀ pos).mpr
    have h₁ : (a v : ℚ)/2≤a v-q := by linarith
    have h₂ : (a v : ℚ)/2≤a v-q-1 := by linarith
    have product := mul_le_mul h₁ h₂ (by positivity) (by linarith)
    nlinarith
  have sum := (sum_le_sum each).trans
    ((sum_le_univ_sum_of_nonneg (fun v => penalty_nonneg q (a v))).trans budget)
  rw [←sum_div] at sum
  have total : (∑ v∈H, (a v : ℚ))≤8*C*q := by linarith
  exact_mod_cast total

variable [DecidableEq V]
def inside (q : ℕ) (A B : Finset V) := 4*q≤5*(A∩B).card
def outside (q : ℕ) (A B : Finset V) := 9*q≤5*(A∪B).card

theorem signals_disjoint (q : ℕ) (positive : 0<q) (A B : Finset V)
    (smallA : 4*A.card≤5*q) (smallB : 4*B.card≤5*q) :
    ¬(inside q A B ∧ outside q A B) := by
  rintro ⟨hi,ho⟩
  unfold inside at hi
  unfold outside at ho
  have eq := card_union_add_card_inter A B
  omega

/-- Two vertices from the same almost-complete conflict part share
everything in the part except their two lists of holes. -/
theorem same_part (q : ℕ) (P A B : Finset V) (large : 9*q≤10*P.card)
    (holesA : 40*(P\A).card≤q) (holesB : 40*(P\B).card≤q) :
    inside q A B := by
  have missing : P\(A∩B)⊆(P\A)∪(P\B) := by
    intro v hv
    obtain ⟨vp,out⟩ := mem_sdiff.mp hv
    by_cases va : v∈A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨vp,fun vb => out (mem_inter.mpr ⟨va,vb⟩)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨vp,va⟩)
  have cap := (card_le_card missing).trans (card_union_le ..)
  have count := card_sdiff_add_card_inter P (A∩B)
  have e := card_le_card (show P∩(A∩B)⊆A∩B from inter_subset_right)
  unfold inside
  omega

theorem diff_part (q : ℕ) (P Q A B : Finset V) (dis : Disjoint P Q)
    (largeP : 19*q≤20*P.card) (largeQ : 19*q≤20*Q.card)
    (holesA : 40*(P\A).card≤q) (holesB : 40*(Q\B).card≤q) :
    outside q A B := by
  have inc : (P∩A)∪(Q∩B)⊆A∪B := union_subset_union (inter_subset_right ..) (inter_subset_right ..)
  have separated : Disjoint (P∩A) (Q∩B) := dis.mono (inter_subset_left ..) (inter_subset_left ..)
  have cnt := card_le_card inc
  rw [card_union_of_disjoint separated] at cnt
  have l := card_sdiff_add_card_inter P A
  have r := card_sdiff_add_card_inter Q B
  unfold outside
  omega

end TuranDegreeRails
