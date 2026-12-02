module

public import Mathlib

/-! # Low-degree moments for a boundary-expanding parity system

A set of checks has a boundary consisting of variables with odd incidence.
Boundary expansion makes the small witness of a low-degree moment unique.
On square roots of degree at most d, signed moments factor over equivalence
classes. The real moment matrix is consequently positive semidefinite.
-/

public section

namespace LocalXorMoments
open Finset
open scoped Classical symmDiff
variable {C V : Type*} [DecidableEq C] [DecidableEq V]

@[expose] def signProduct (b : C → ℝ) (U : Finset C) : ℝ := ∏ c∈U, b c

theorem signProduct_square (b : C → ℝ) (sign : ∀ c, b c*b c=1) (U : Finset C) :
    signProduct b U * signProduct b U=1 := by
  simp only [signProduct,←prod_mul_distrib,sign,prod_const_one]

theorem signProduct_symm (b : C → ℝ) (sign : ∀ c, b c*b c=1) (U W : Finset C) :
    signProduct b (U∆W)=signProduct b U * signProduct b W := by
  have decomp (P Q : Finset C) :
      signProduct b (P\Q) * signProduct b (P∩Q)=signProduct b P := by
    unfold signProduct
    rw [←prod_union]
    · congr 1
      ext c
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    · exact disjoint_left.mpr fun c h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
  have both := signProduct_square b sign (U∩W)
  rw [←decomp U W,←decomp W U,inter_comm W U]
  change signProduct b ((U\W)∪(W\U))=_
  have sep : Disjoint (U\W) (W\U) :=
    disjoint_left.mpr fun c h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  rw [show signProduct b ((U\W)∪(W\U))=signProduct b (U\W)*signProduct b (W\U) from prod_union sep]
  linear_combination -(signProduct b (U\W)*signProduct b (W\U))*both

theorem symm_card {A : Type*} [DecidableEq A] (S T : Finset A) :
    (S∆T).card ≤ S.card+T.card := (card_le_card symmDiff_subset_union).trans (card_union_le ..)

/-- A boundary is linear over symmetric difference. The finite graph or
hypergraph can be given directly by its rows using 'ofRows' below. -/
structure Boundary (C V : Type*) [DecidableEq C] [DecidableEq V] where
  map : Finset C → Finset V
  zero : map ∅=∅
  add : ∀ U W, map (U∆W)=map U ∆ map W

noncomputable def incidenceSign (row : C → Finset V) (v : V) (c : C) : ℝ :=
  if v∈row c then -1 else 1

theorem incidence_square (row : C → Finset V) (v : V) (c : C) :
    incidenceSign row v c*incidenceSign row v c=1 := by
  unfold incidenceSign
  split <;> norm_num

theorem signProduct_cases (b : C → ℝ) (sign : ∀ c, b c*b c=1) (U : Finset C) :
    signProduct b U=1 ∨ signProduct b U= -1 := by
  have eq := signProduct_square b sign U
  exact mul_self_eq_one_iff.mp eq

noncomputable def ofRows [Fintype V] (row : C → Finset V) : Boundary C V where
  map U := univ.filter fun v => signProduct (incidenceSign row v) U= -1
  zero := by ext v; norm_num [signProduct]
  add U W := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Finset.mem_symmDiff]
    rw [signProduct_symm _ (incidence_square row v)]
    rcases signProduct_cases _ (incidence_square row v) U with h|h <;>
      rcases signProduct_cases _ (incidence_square row v) W with g|g <;> norm_num [h,g]

@[simp] theorem ofRows_singleton [Fintype V] (row : C → Finset V) (c : C) :
    (ofRows row).map {c}=row c := by
  ext v
  by_cases h : v∈row c <;> norm_num [ofRows,signProduct,incidenceSign,h]

variable (B : Boundary C V) (b : C → ℝ) (d : ℕ)

/-- The expansion estimate is needed only on small sets of checks. -/
def Expands := ∀ U : Finset C, U.card≤20*d → U.card≤2*(B.map U).card

def Witness (A : Finset V) (U : Finset C) := U.card≤10*d ∧ B.map U=A

def HasWitness (A : Finset V) := ∃ U, Witness B d A U

noncomputable def moment (A : Finset V) : ℝ :=
  if h : HasWitness B d A then signProduct b h.choose else 0

theorem witness_unique (expands : Expands B d) {A : Finset V} {U W : Finset C}
    (hu : Witness B d A U) (hw : Witness B d A W) : U=W := by
  have sz := symm_card U W
  have empty : B.map (U∆W)=∅ := by rw [B.add,hu.2,hw.2]; simp
  have full := expands (U∆W) (by have := hu.1; have := hw.1; omega)
  rw [empty,card_empty] at full
  exact Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (by omega))

theorem moment_witness (expands : Expands B d) {A : Finset V} {U : Finset C}
    (h : Witness B d A U) : moment B b d A=signProduct b U := by
  have yes : HasWitness B d A := ⟨U,h⟩
  rw [moment,dif_pos yes,witness_unique B d expands yes.choose_spec h]

theorem moment_empty (expands : Expands B d) : moment B b d ∅=1 := by
  rw [moment_witness B b d expands (show Witness B d ∅ ∅ from ⟨by simp,B.zero⟩)]
  simp [signProduct]

theorem witness_short (expands : Expands B d) {A : Finset V} {U : Finset C}
    (w : Witness B d A U) (a : A.card≤2*d) : U.card≤4*d := by
  have sz := expands U (by have := w.1; omega)
  rw [w.2] at sz
  omega

/-- Toggling one check imposes the corresponding parity equation on moments. -/
theorem moment_row (expands : Expands B d) (positive : 0<d) (sign : ∀ c, b c*b c=1)
    (A : Finset V) (c : C) (small : A.card≤2*d) (small' : (A∆B.map {c}).card≤2*d) :
    moment B b d (A∆B.map {c})=moment B b d A*b c := by
  have toggle {I : Finset V} {U : Finset C} (w : Witness B d I U) (cap : I.card≤2*d) :
      Witness B d (I∆B.map {c}) (U∆{c}) := by
    refine ⟨?_,by rw [B.add,w.2]⟩
    have len := witness_short B d expands w cap
    have add := symm_card U {c}
    simp only [card_singleton] at add
    omega
  by_cases yes : HasWitness B d A
  · obtain ⟨U,w⟩ := yes
    rw [moment_witness B b d expands (toggle w small),moment_witness B b d expands w,
        signProduct_symm b sign]
    simp [signProduct]
  · have no : ¬HasWitness B d (A∆B.map {c}) := by
      rintro ⟨U,w⟩
      have g := toggle w small'
      rw [symmDiff_symmDiff_cancel_right] at g
      exact yes ⟨_,g⟩
    simp [moment,yes,no]

abbrev Index (V : Type*) [DecidableEq V] (d : ℕ) := {A : Finset V // A.card≤d}

theorem together (expands : Expands B d) {S T R : Index V d}
    {U W : Finset C} (hu : Witness B d (S.val∆T.val) U) (hw : Witness B d (T.val∆R.val) W) :
    Witness B d (S.val∆R.val) (U∆W) := by
  refine ⟨?_,?_⟩
  · have shortU := witness_short B d expands hu (by have := symm_card S.val T.val; have := S.2; have := T.2; omega)
    have shortW := witness_short B d expands hw (by have := symm_card T.val R.val; have := T.2; have := R.2; omega)
    have sz := symm_card U W
    omega
  · rw [B.add,hu.2,hw.2,symmDiff_assoc,symmDiff_symmDiff_cancel_left]

def classes (expands : Expands B d) : Setoid (Index V d) where
  r S T := HasWitness B d (S.val∆T.val)
  iseqv := {
    refl := fun S => ⟨∅,by simp [Witness,B.zero]⟩
    symm := fun {S T} h => by simpa only [symmDiff_comm T.val S.val] using h
    trans := fun ⟨U,hu⟩ ⟨W,hw⟩ => ⟨_,together B d expands hu hw⟩ }

theorem moment_trans (expands : Expands B d) (sign : ∀ c, b c*b c=1) {S T R : Index V d}
    (st : (classes B d expands).r S T) (tr : (classes B d expands).r T R) :
    moment B b d (S.val∆R.val)=moment B b d (S.val∆T.val) * moment B b d (T.val∆R.val) := by
  obtain ⟨U,hu⟩ := st
  obtain ⟨W,hw⟩ := tr
  rw [moment_witness B b d expands (together B d expands hu hw),moment_witness B b d expands hu,
    moment_witness B b d expands hw,signProduct_symm b sign]

noncomputable def momentMatrix (V : Type*) [DecidableEq V] {C : Type*} [DecidableEq C]
    (B : Boundary C V) (b : C → ℝ) (d : ℕ) : Matrix (Index V d) (Index V d) ℝ :=
  fun S T => moment B b d (S.val∆T.val)

/-- The moment matrix is a Gram matrix with one real coordinate for each
class of monomials linked by small sets of checks. -/
theorem positive_semidefinite [Fintype V] (expands : Expands B d) (sign : ∀ c, b c*b c=1) :
    (momentMatrix V B b d).PosSemidef := by
  classical
  let E := classes B d expands
  let Q := Quotient E
  letI : Fintype Q := Fintype.ofFinite Q
  let cl (S : Index V d) : Q := Quotient.mk E S
  let F : Matrix Q (Index V d) ℝ := fun q S =>
    if cl S=q then moment B b d (S.val∆q.out.val) else 0
  have eq : momentMatrix V B b d=F.conjTranspose*F := by
    ext S T
    change moment B b d (S.val∆T.val)=∑ q : Q, star (F q S)*F q T
    simp only [star_trivial]
    by_cases same : cl S=cl T
    · rw [sum_eq_single (cl S)]
      · have memS : E.r S (cl S).out := Quotient.exact (Quotient.out_eq (cl S)).symm
        have memT : E.r (cl S).out T := Quotient.exact ((Quotient.out_eq (cl S)).trans same)
        simpa [F,same.symm,symmDiff_comm (cl S).out.val T.val] using
          (moment_trans B b d expands sign memS memT)
      · intro q _ ne
        simp [F,Ne.symm ne]
      · simp
    · have no : ¬HasWitness B d (S.val∆T.val) := fun h => same (Quotient.sound h)
      rw [moment,dif_neg no]
      symm
      apply sum_eq_zero
      intro q _
      by_cases h : cl S=q
      · have ne : cl T≠q := fun e => same (h.trans e.symm)
        simp [F,ne]
      · simp [F,h]
  rw [eq]
  exact Matrix.posSemidef_conjTranspose_mul_self F

end LocalXorMoments
