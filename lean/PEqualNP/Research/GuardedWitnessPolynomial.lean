module

public import PEqualNP.Research.DenseCliqueWitness

/-! # A sign polynomial for a total extension on one layer

Sum the squarefree monomials of the valid witnesses. A linear term in the
Hamming weight enforces the prescribed values on every other layer.
-/

public section

namespace GuardedWitnessPolynomial
open Finset MvPolynomial
open scoped Classical
variable {E : Type*} [DecidableEq E]

noncomputable def bit (H : Finset E) (e : E) : ℤ := if e∈H then 1 else 0

noncomputable def witnessMonomial (F : Finset E) : MvPolynomial E ℤ := ∏ e∈F, X e

theorem eval_witness (H F : Finset E) :
    eval (bit H) (witnessMonomial F)=(if F⊆H then 1 else 0) := by
  classical
  rw [witnessMonomial,eval_prod]
  simp only [eval_X]
  by_cases good : F⊆H
  · rw [ite_eq_left good]
    exact prod_eq_one (fun e he => by simp [bit,good he])
  · rw [ite_eq_right good]
    obtain ⟨e,he,out⟩ := Finset.not_subset.mp good
    exact prod_eq_zero he (by simp [bit,out])

theorem degree_witness (F : Finset E) : (witnessMonomial F).totalDegree≤F.card := by
  simpa [witnessMonomial] using totalDegree_finsetProd F (fun e => (X e : MvPolynomial E ℤ))

noncomputable def witnesses (K : Finset (Finset E)) (H : Finset E) := K.filter (fun F => F⊆H)

noncomputable def value (K : Finset (Finset E)) (ground : Finset E) (h : ℕ) : MvPolynomial E ℤ :=
  C 2 * (∑ F∈K, witnessMonomial F) + C (-1) +
    C (2*(K.card : ℤ)+2) * (C (h : ℤ) + C (-1) * ∑ e∈ground, X e)

theorem evaluate (K : Finset (Finset E)) (ground H : Finset E) (sub : H⊆ground) (h : ℕ) :
    eval (bit H) (value K ground h)=
    2*((witnesses K H).card : ℤ)-1+(2*(K.card : ℤ)+2)*((h : ℤ)-H.card) := by
  classical
  have all : ground∩H=H := inter_eq_right.mpr sub
  simp only [value,map_add,map_mul,eval_C,eval_sum,eval_X,eval_witness]
  simp [bit,witnesses,Finset.sum_boole,all]
  ring

theorem degree_value (K : Finset (Finset E)) (ground : Finset E) (h d : ℕ)
    (short : ∀ F∈K, F.card≤d) : (value K ground h).totalDegree≤ max 1 d := by
  classical
  have win : (∑ F∈K, witnessMonomial F).totalDegree≤d :=
    totalDegree_finsetSum_le (fun F hF => (degree_witness F).trans (short F hF))
  have lin : (∑ e∈ground, (X e : MvPolynomial E ℤ)).totalDegree≤1 :=
    totalDegree_finsetSum_le (fun _ _ => by simp)
  have scalar (r : ℤ) (p : MvPolynomial E ℤ) : (C r*p).totalDegree≤p.totalDegree := by
    simpa only [totalDegree_C,zero_add] using totalDegree_mul (C r) p
  apply (totalDegree_add ..).trans
  apply max_le
  · apply (totalDegree_add ..).trans
    exact max_le ((scalar ..).trans (win.trans (le_max_right ..))) (by simp)
  · apply (scalar ..).trans
    apply (totalDegree_add ..).trans
    exact max_le (by rw [totalDegree_C]; omega) ((scalar ..).trans (lin.trans (le_max_left ..)))

theorem sign_value (K : Finset (Finset E)) (ground H : Finset E) (sub : H⊆ground) (h : ℕ) :
    0<eval (bit H) (value K ground h) ↔
      H.card<h ∨ (H.card=h ∧ ∃ F∈K, F⊆H) := by
  rw [evaluate _ _ _ sub h]
  have num : (witnesses K H).card≤K.card := card_le_card (filter_subset ..)
  have yes : (∃ F∈K, F⊆H) ↔ 0<(witnesses K H).card := by
    rw [card_pos]
    simp [witnesses,Finset.Nonempty]
  rw [yes]
  rcases lt_trichotomy H.card h with less|eq|more
  · have ge : (1 : ℤ)≤(h : ℤ)-H.card := by omega
    have big : 2*(K.card : ℤ)+2≤(2*(K.card : ℤ)+2)*((h : ℤ)-H.card) := by
      simpa using (mul_le_mul_of_nonneg_left ge (show 0≤2*(K.card : ℤ)+2 by positivity))
    exact ⟨fun _ => Or.inl less,fun _ => by omega⟩
  · rw [eq,sub_self,mul_zero,add_zero]
    simp only [lt_self_iff_false,true_and,false_or]
    omega
  · have le : (h : ℤ)-H.card≤ -1 := by omega
    have small := mul_le_mul_of_nonneg_left le (show 0≤2*(K.card : ℤ)+2 by positivity)
    simp only [mul_neg,mul_one] at small
    omega

open DenseCliqueCoverKernel

/-- In the missing-edge coordinates this is the full extension, including
both off-layer values. The graph or hypergraph is a subset of 'ground'. -/
theorem dense_cover (ground : Family E) (nonempty : ∀ e∈ground, e.Nonempty) (k t : ℕ) :
    ∃ p : MvPolynomial (Finset E) ℤ, p.totalDegree≤ max 1 (2*t) ∧
      ∀ H⊆ground, (0<eval (bit H) p ↔
        H.card<k+t ∨ (H.card=k+t ∧ ∃ S : Finset E, Hits H S ∧ S.card≤k)) := by
  classical
  let K := ground.powerset.filter fun F => F.card≤2*t ∧ Saves F t
  refine ⟨value K ground (k+t),degree_value _ _ _ _ (fun _ h => (mem_filter.mp h).2.1),?_⟩
  intro H sub
  rw [sign_value _ _ _ sub]
  apply or_congr_right
  apply and_congr_right
  intro layer
  have save : Saves H t ↔ ∃ S : Finset E, Hits H S ∧ S.card≤k := by
    unfold Saves
    simp only [layer,Nat.add_le_add_iff_right]
  rw [←save,small_witness H t (fun e he => nonempty e (sub he))]
  constructor
  · rintro ⟨F,hf,fh⟩
    exact ⟨F,fh,(mem_filter.mp hf).2⟩
  · rintro ⟨F,fh,len,ok⟩
    exact ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (fh.trans sub),len,ok⟩,fh⟩

end GuardedWitnessPolynomial
