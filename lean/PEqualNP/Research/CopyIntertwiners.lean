module

public import Mathlib

/-! # The change of basis for finitely many tagged copies

A block selected by orbit tags can carry an arbitrary common matrix of
coefficients. One block-diagonal change of basis intertwines all such
blocks simultaneously, independently of the tag-set cardinality.
-/

public section

namespace CopyIntertwiners
open Matrix
open scoped Kronecker
variable {K I V W : Type*} [CommSemiring K] [Fintype I] [DecidableEq I]
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem blocks (T : Matrix I I K) (A : Matrix V V K) (B : Matrix W W K) (S : Matrix W V K)
    (h : B*S=S*A) :
    (T ⊗ₖ B)*((1 : Matrix I I K) ⊗ₖ S)=((1 : Matrix I I K) ⊗ₖ S)*(T ⊗ₖ A) := by
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,one_mul,h]

theorem inverse (S : Matrix W V K) (L : Matrix V W K) (left : L*S=1) (right : S*L=1) :
    (((1 : Matrix I I K) ⊗ₖ L)*((1 : Matrix I I K) ⊗ₖ S)=1) ∧
      (((1 : Matrix I I K) ⊗ₖ S)*((1 : Matrix I I K) ⊗ₖ L)=1) := by
  constructor <;> rw [←Matrix.mul_kronecker_mul,one_mul] <;> simp [left,right]

end CopyIntertwiners
