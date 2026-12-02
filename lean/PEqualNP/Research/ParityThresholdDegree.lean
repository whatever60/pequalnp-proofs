module

public import PEqualNP.Research.LocalXorMoments

/-! # The real polynomial threshold degree of parity

Toggling an unused coordinate changes the sign character and preserves the
monomial. The resulting zero Fourier coefficient is incompatible with a
polynomial that has the prescribed sign on every Boolean input.
-/

public section

namespace ParityThresholdDegree
open Finset MvPolynomial
open scoped Classical symmDiff
variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable def character (S : Finset I) : ℝ := LocalXorMoments.signProduct (fun _ => -1) S
noncomputable def bit (S : Finset I) (i : I) : ℝ := if i∈S then 1 else 0

@[simp] theorem char_empty : character (∅ : Finset I)=1 := by simp [character,LocalXorMoments.signProduct]

theorem char_cases (S : Finset I) : character S=1 ∨ character S= -1 :=
  LocalXorMoments.signProduct_cases _ (fun _ => by norm_num) S

theorem char_flip (S : Finset I) (i : I) : character (S∆{i})= -character S := by
  unfold character
  rw [LocalXorMoments.signProduct_symm _ (fun _ => by norm_num)]
  simp [LocalXorMoments.signProduct]

def toggle (i : I) : Equiv.Perm (Finset I) where
  toFun S := S∆{i}
  invFun S := S∆{i}
  left_inv := fun S => symmDiff_symmDiff_cancel_right {i} S
  right_inv := fun S => symmDiff_symmDiff_cancel_right {i} S

theorem cancel (f : Finset I → ℝ) (i : I) (ignore : ∀ S, f (S∆{i})=f S) :
    ∑ S, character S*f S=0 := by
  have pair := Equiv.sum_comp (toggle i) (fun S => character S*f S)
  change (∑ S, character (S∆{i})*f (S∆{i}))=∑ S, character S*f S at pair
  simp only [char_flip,ignore,neg_mul,sum_neg_distrib] at pair
  linarith

theorem monomial_ignores (m : I →₀ ℕ) (c : ℝ) (i : I) (outside : i∉m.support) (S : Finset I) :
    eval (bit (S∆{i})) (monomial m c)=eval (bit S) (monomial m c) := by
  simp only [eval_monomial,Finsupp.prod]
  congr 1
  apply prod_congr rfl
  intro j hj
  have ne : j≠i := fun e => outside (e ▸ hj)
  simp [bit,Finset.mem_symmDiff,ne]

theorem orthogonal (p : MvPolynomial I ℝ) (small : p.totalDegree<Fintype.card I) :
    ∑ S, character S*eval (bit S) p=0 := by
  classical
  have swap (S : Finset I) : eval (bit S) p=∑ m∈p.support, eval (bit S) (monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum]
    rw [eval_sum]
  simp only [swap,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have card : m.support.card ≤ m.sum (fun _ e => e) := calc
    _ = ∑ _i∈m.support, 1 := by simp
    _ ≤ _ := sum_le_sum (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have lt := lt_of_le_of_lt (card.trans (le_totalDegree hm)) small
  obtain ⟨i,_,outside⟩ := exists_mem_notMem_of_card_lt_card (show m.support.card<(univ : Finset I).card by simpa using lt)
  exact cancel _ i (monomial_ignores m _ i outside)

theorem signed_correlation (f : Finset I → ℝ) (recognizes : ∀ S, 0<f S ↔ character S=1) :
    0<∑ S, character S*f S := by
  have nonneg (S : Finset I) : 0≤character S*f S := by
    rcases char_cases S with eq|eq
    · rw [eq,one_mul]
      exact ((recognizes S).mpr eq).le
    · have no : ¬0<f S := fun h => by have bad := (recognizes S).mp h; linarith
      rw [eq,neg_one_mul]; linarith
  apply sum_pos' (fun S _ => nonneg S)
  exact ⟨∅,mem_univ _,by simpa using (recognizes ∅).mpr char_empty⟩

theorem degree_lower (p : MvPolynomial I ℝ) (recognizes : ∀ S, 0<eval (bit S) p ↔ character S=1) :
    Fintype.card I≤p.totalDegree := by
  by_contra small
  have pos := signed_correlation (fun S => eval (bit S) p) recognizes
  rw [orthogonal p (by omega)] at pos
  exact lt_irrefl _ pos

end ParityThresholdDegree
