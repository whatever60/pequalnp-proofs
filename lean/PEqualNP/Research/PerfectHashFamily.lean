import PEqualNP.Research.MarkedClique
import Mathlib.Data.Fintype.CardEmbedding

/-!
# A small family of perfect hash maps

With `2s` colors, a random coloring is injective on any specified set of at most
`s` vertices with probability at least `2⁻ˢ`. Counting independent choices gives a
family of at most `2^s (v+1)` maps that simultaneously handles all vertex sets.
All counts below use natural numbers.
-/

namespace PerfectHashFamily
open Finset Function MarkedClique

private theorem binomial_first (a b j : ℕ) :
    a^(j+1) + (j+1)*b*a^j ≤ (a+b)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ (a^(j+1)+(j+1)*b*a^j)*(a+b) := by
        rw [pow_succ a (j+1), pow_succ a j]
        nlinarith [Nat.zero_le ((j+1)*b*a^j*b)]
      _ ≤ (a+b)^(j+1)*(a+b) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ ..).symm

private theorem halve {bad total d : ℕ} (dpos : 0 < d) (le : bad ≤ total)
    (fraction : total ≤ d*(total-bad)) : 2*bad^d ≤ total^d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt dpos)
  have first := binomial_first bad (total-bad) j
  rw [Nat.add_sub_of_le le] at first
  have bump := Nat.mul_le_mul_right (bad^j) (le.trans fraction)
  calc
    2*bad^(j+1) = bad^(j+1) + bad*bad^j := by rw [pow_succ]; ring
    _ ≤ _ := (Nat.add_le_add_left bump _).trans first

private noncomputable def goodEquiv {V D : Type*} [Fintype V] [DecidableEq V] (W : Finset V) :
    {h : V → D // Set.InjOn h (W : Set V)} ≃ ((↑W ↪ D) × (↑(Wᶜ) → D)) where
  toFun H := (⟨fun u => H.1 u.1, fun u v eq => Subtype.ext (H.2 u.2 v.2 eq)⟩, fun v => H.1 v.1)
  invFun z := ⟨fun v => if h : v ∈ W then z.1 ⟨v,h⟩ else z.2 ⟨v,mem_compl.mpr h⟩,
    fun u hu v hv eq => by
      change u ∈ W at hu
      change v ∈ W at hv
      simp only [dite_eq_left hu, dite_eq_left hv] at eq
      exact congrArg Subtype.val (z.1.injective eq)⟩
  left_inv z := by apply Subtype.ext; funext v; by_cases hv : v ∈ W <;> simp [hv] <;> rfl
  right_inv z := by
    apply Prod.ext
    · ext u; simp
    · funext u; simp [mem_compl.mp u.2]

private theorem desc_lower (s u : ℕ) (us : u ≤ s) : s^u ≤ (2*s).descFactorial u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.mul_comm ((2*s)-u)]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

open scoped Classical in
private theorem good_fraction {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (W : Finset V) (small : W.card ≤ s) :
    Fintype.card (V → Fin (2*s)) ≤ 2^s * Fintype.card {h : V → Fin (2*s) // Set.InjOn h (W : Set V)} := by
  rw [Fintype.card_congr (goodEquiv W), Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
  have part := card_add_card_compl W
  calc
    (2*s)^(Fintype.card V) = (2*s)^W.card*(2*s)^Wᶜ.card := by rw [← pow_add, part]
    _ = (2^W.card * s^W.card) * (2*s)^Wᶜ.card := by rw [mul_pow]
    _ ≤ (2^s * (2*s).descFactorial W.card) * (2*s)^Wᶜ.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small) (desc_lower _ _ small))
    _ = _ := by ring

open scoped Classical in
/-- A finite set-cover estimate. The index bound is polynomial in the number of
vertices because there are at most `2^v` sets that need a distinct coloring. -/
private theorem sampled_cover {U H : Type*} [Fintype U] [Fintype H] [Nonempty H]
    (P : U → H → Prop) {v d : ℕ} (number : Fintype.card U ≤ 2^v) (dpos : 0 < d)
    (fraction : ∀ u, Fintype.card H ≤ d * Fintype.card {h : H // P u h}) :
    ∃ f : Fin (d*(v+1)) → H, ∀ u, ∃ j, P u (f j) := by
  classical
  let L := d*(v+1)
  let T := Fintype.card H
  let bad (u : U) := Fintype.card {h : H // ¬ P u h}
  let BadSeq (u : U) := Fin L → {h : H // ¬ P u h}
  have cap (u : U) : 2^(v+1) * (bad u)^L ≤ T^L := by
    have split : Fintype.card {h : H // P u h} + bad u = T := by
      dsimp [bad,T]
      rw [Fintype.card_subtype_compl]
      have so := Fintype.card_le_of_injective (fun h : {h : H // P u h} => h.val) Subtype.val_injective
      omega
    have one := halve (bad := bad u) (total := T) dpos (by omega) (by have := fraction u; change T ≤ _ at this; rwa [show T - bad u = Fintype.card {h : H // P u h} by omega])
    have many := Nat.pow_le_pow_left one (v+1)
    simpa only [mul_pow, ← pow_mul, L] using many
  by_contra none
  push Not at none
  choose which fail using none
  let tag (f : Fin L → H) : Σ u : U, BadSeq u := ⟨which f, fun j => ⟨f j,fail f j⟩⟩
  let forget (z : Σ u : U, BadSeq u) : Fin L → H := fun j => (z.2 j).val
  have inj : Injective tag := fun x y eq => congrArg forget eq
  have count := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma] at count
  have sizes (u : U) : Fintype.card (BadSeq u) = (bad u)^L := by simp [BadSeq,bad]
  simp only [sizes] at count
  have upper := Finset.sum_le_sum (fun u (_ : u ∈ (univ : Finset U)) => cap u)
  rw [← mul_sum] at upper
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at upper
  have badBound : 2^(v+1)*T^L ≤ 2^v*T^L := (Nat.mul_le_mul_left _ count).trans
    (upper.trans (Nat.mul_le_mul_right _ number))
  have pos : 0 < T^L := Nat.pow_pos (Fintype.card_pos (α := H))
  have larger : 2^v < 2^(v+1) := by rw [pow_succ]; have := Nat.two_pow_pos v; omega
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right larger pos)) badBound

/-- Single-exponential in the size of the witness, with a factor `v+1`. -/
theorem exists_perfect (V : Type*) [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) :
    ∃ family : Finset (V → Fin (2*s)), Perfect family s ∧ family.card ≤ 2^s*(Fintype.card V+1) := by
  classical
  let _ : NeZero (2*s) := ⟨by omega⟩
  let P (W : Finset V) (h : V → Fin (2*s)) := W.card ≤ s → Set.InjOn h (W : Set V)
  have fraction (W : Finset V) : Fintype.card (V → Fin (2*s)) ≤
      2^s * Fintype.card {h : V → Fin (2*s) // P W h} := by
    by_cases small : W.card ≤ s
    · simpa [P, small] using good_fraction s W small
    · have eq : Fintype.card {h : V → Fin (2*s) // P W h} = Fintype.card (V → Fin (2*s)) := by
        simp [P, small]
      rw [eq]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨f, works⟩ := sampled_cover (H := V → Fin (2*s)) P (v := Fintype.card V) (by simp) (Nat.two_pow_pos s) (fun u => by
    convert fraction u using 1
    congr 2; apply Subsingleton.elim)
  refine ⟨univ.image f, ?_, by simpa using (card_image_le (s := univ) (f := f))⟩
  intro W small
  obtain ⟨j, usable⟩ := works W
  exact ⟨f j, mem_image_of_mem _ (mem_univ j), usable small⟩

end PerfectHashFamily
