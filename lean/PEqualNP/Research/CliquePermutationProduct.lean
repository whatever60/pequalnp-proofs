import PEqualNP.Research.CliquePermutationLayers

/-! # A closed permutation program is a clique on a fixed edge layer

Layerwise changes of state names put all but the last instruction equal to the
identity. The last instruction is the ordered product of the whole program.
This proves that a fixed product gives one unlabelled graph, while the clique
test asks if this product has a fixed point.
-/

namespace CliquePermutationLayers
open Finset SimpleGraph
open scoped Classical
variable {σ : Type*}

abbrev Layers (n : ℕ) := Fin (n+3)
abbrev rotate (n : ℕ) := finRotate (n+3)

theorem no_loop {n : ℕ} (i : Layers n) : rotate n i≠i := by
  intro eq
  have e := congrArg Fin.val eq
  rw [coe_finRotate] at e
  split at e <;> simp_all <;> omega

theorem no_two {n : ℕ} (i : Layers n) : rotate n (rotate n i)≠i := by
  intro eq
  have e := congrArg Fin.val eq
  rw [coe_finRotate,coe_finRotate] at e
  by_cases hi : i=Fin.last (n+2)
  · subst i
    have last : rotate n (Fin.last (n+2))=0 := finRotate_last
    change rotate n (rotate n (Fin.last (n+2)))=Fin.last (n+2) at eq
    rw [last,finRotate_apply_zero] at eq
    have e1 := congrArg Fin.val eq
    simp [Fin.val_one'] at e1 <;> omega
  · split at e
    · have z : i.val=0 := by omega
      have zi : i=0 := Fin.ext z
      have ni : rotate n i=Fin.last (n+2) := by assumption
      rw [zi,finRotate_apply_zero] at ni
      have e1 := congrArg Fin.val ni
      simp [Fin.val_one'] at e1 <;> omega
    · omega

variable {n : ℕ} (P : Layers n → Equiv.Perm σ)

def prefixPerm : ℕ → Equiv.Perm σ
  | 0 => Equiv.refl σ
  | k+1 => (prefixPerm k).trans (P ⟨k%(n+3), Nat.mod_lt _ (by omega)⟩)

@[simp] theorem prefix_zero : prefixPerm P 0=Equiv.refl _ := rfl

theorem prefix_step (i : Layers n) : prefixPerm P (i.val+1)=(prefixPerm P i.val).trans (P i) := by
  simp only [prefixPerm,Nat.mod_eq_of_lt i.isLt]

abbrev product := prefixPerm P (n+3)

def canonical (ρ : Equiv.Perm σ) (i : Layers n) : Equiv.Perm σ :=
  if i=Fin.last (n+2) then ρ else Equiv.refl σ

/-- Conjugating each matching by the two neighboring prefixPerm permutations leaves
only the closing permutation. -/
def canonicalIso : graph (rotate n) P ≃g graph (rotate n) (canonical (product P)) :=
  rename _ P (fun i => (prefixPerm P i.val).symm) (by
    intro i a
    by_cases last : i=Fin.last (n+2)
    · subst i
      have wrap : rotate n (Fin.last (n+2))=0 := finRotate_last
      have close := prefix_step P (Fin.last (n+2))
      change prefixPerm P (n+3)=_ at close
      simp only [wrap,Fin.val_zero,prefix_zero,Equiv.refl_symm,Equiv.refl_apply,canonical,ite_true,product,close,
        Equiv.trans_apply,Equiv.apply_symm_apply]
    · have move := coe_finRotate_of_ne_last last
      change (rotate n i).val=i.val+1 at move
      simp only [move,prefix_step,Equiv.symm_trans_apply,Equiv.symm_apply_apply,canonical,last,ite_false,Equiv.refl_apply])

/-- All choices on a full cycle exist exactly when its product fixes a state. -/
theorem section_iff_fixed : (∃ z, Section (rotate n) P z) ↔ ∃ a : σ, product P a=a := by
  constructor
  · rintro ⟨z,sec⟩
    have at_i (k : ℕ) (hk : k<n+3) : z ⟨k,hk⟩=prefixPerm P k (z 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        let i : Layers n := ⟨k,by omega⟩
        have step : rotate n i=⟨k+1,hk⟩ := finRotate_of_lt (by omega)
        have eq := sec i
        rw [step] at eq
        have pk := prefix_step P i
        change prefixPerm P (k+1)=_ at pk
        rw [pk,Equiv.trans_apply,←ih (by omega)]
        exact eq
    refine ⟨z 0,?_⟩
    have e := sec (Fin.last (n+2))
    rw [show rotate n (Fin.last (n+2))=0 from finRotate_last] at e
    have pk := prefix_step P (Fin.last (n+2))
    change product P=_ at pk
    rw [pk,Equiv.trans_apply,Fin.val_last,←at_i (n+2) (by omega)]
    exact e.symm
  · rintro ⟨a,fixed⟩
    refine ⟨fun i => prefixPerm P i.val a,?_⟩
    intro i
    by_cases last : i=Fin.last (n+2)
    · subst i
      have pk := prefix_step P (Fin.last (n+2))
      change product P=_ at pk
      rw [pk,Equiv.trans_apply] at fixed
      exact (show prefixPerm P ((rotate n (Fin.last (n+2))).val) a=a by rw [finRotate_last]; rfl).trans fixed.symm
    · have move := coe_finRotate_of_ne_last last
      change (rotate n i).val=i.val+1 at move
      simp only [move,prefix_step,Equiv.trans_apply]

variable [Fintype σ]

theorem clique_iff_fixed : (∃ A : Finset (Layers n × σ), A.card=n+3 ∧
    (graph (rotate n) P).IsClique (A : Set (Layers n × σ))) ↔ ∃ a : σ, product P a=a := by
  simpa only [Fintype.card_fin] using (clique_iff_section (rotate n) P no_loop).trans (section_iff_fixed P)

theorem fixed_weight : 2*(graph (rotate n) P).edgeFinset.card=(n+3)*Fintype.card σ*
    ((n+3)*Fintype.card σ-1-3*(Fintype.card σ-1)) := by
  simpa only [Fintype.card_fin] using layer_weight (rotate n) P no_loop no_two

end CliquePermutationLayers
