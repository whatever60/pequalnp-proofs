module

public import Mathlib

/-! # Exact imbalance of a partition relative to balanced Turán parts

The discrete quadratic has zeros precisely at the two balanced part sizes.
Summing it turns a global edge deficit into a pointwise lower bound for the
part sizes, uniformly in the number of parts.
-/

public section
namespace TuranStabilityArithmetic
open Finset
variable {I : Type*} [Fintype I]

def imbalanceTerm (q s : ℕ) : ℤ := ((s : ℤ)-q)*(s-q-1)
def completeTwice (s : ℕ) : ℤ := (s : ℤ)*(s-1)
def balancedTwice (n r q : ℕ) : ℤ := 2*(q : ℤ)*n-r*q*(q+1)

theorem term_nonneg (q s : ℕ) : 0 ≤ imbalanceTerm q s := by
  unfold imbalanceTerm
  by_cases h : s≤q
  · have h' : (s : ℤ)≤q := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · have h' : (q : ℤ)+1 ≤ s := by exact_mod_cast (by omega : q+1 ≤ s)
    exact mul_nonneg (by omega) (by omega)

theorem total_identity (q : ℕ) (s : I → ℕ) :
    (∑ i, completeTwice (s i))=balancedTwice (∑ i,s i) (Fintype.card I) q+
      ∑ i, imbalanceTerm q (s i) := by
  have single (i : I) : completeTwice (s i)=
      2*(q : ℤ)*s i-q*(q+1)+imbalanceTerm q (s i) := by
    unfold completeTwice imbalanceTerm; ring
  simp_rw [single]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp [balancedTwice,Nat.cast_sum]
  ring

theorem minimum_size (q C : ℕ) (s : I → ℕ) (big : 10000*(C+1)≤q)
    (cost : (∑ i, imbalanceTerm q (s i))≤4*(C : ℤ)*q) (i : I) :
    98*q≤100*s i := by
  have one := single_le_sum (f := fun j => imbalanceTerm q (s j))
    (fun j _ => term_nonneg q (s j)) (mem_univ i)
  have one' := one.trans cost
  unfold imbalanceTerm at one'
  have large : 10000*((C : ℤ)+1)≤q := by exact_mod_cast big
  by_contra! small
  have small' : 100*(s i : ℤ)<98*q := by exact_mod_cast small
  have d : (q : ℤ)<50*(q-s i) := by omega
  have dpos : 0<(q : ℤ)-s i := by omega
  have square := mul_self_lt_mul_self (by positivity : (0 : ℤ)≤q) d
  nlinarith [mul_nonneg (show 0≤(q : ℤ) by positivity) (show 0≤(q : ℤ)-10000*C by omega)]

/-- The bookkeeping after choosing a stable partition.  All edge counts
in this statement count unordered pairs. -/
theorem edit_budget {A B D δ C q : ℕ}
    (account : D+B=δ+A) (holes : A≤δ) (near : δ≤C*q) :
    D+B≤2*C*q ∧ A+B≤3*C*q := by
  constructor <;> nlinarith

theorem few_large (f : I → ℕ) (p h : ℕ) (pos : 0<p)
    (budget : ∑ i, f i≤h*p) :
    (univ.filter (fun i => p≤f i)).card≤h := by
  classical
  let S := univ.filter (fun i => p≤f i)
  have low : S.card*p≤∑ i∈S, f i := by
    calc
      _ = ∑ _i∈S,p := by simp
      _ ≤ _ := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
  have full : (∑ i∈S, f i)≤∑ i, f i :=
    sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  exact Nat.le_of_mul_le_mul_right ((low.trans full).trans budget) pos

end TuranStabilityArithmetic
