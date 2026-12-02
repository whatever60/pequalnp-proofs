import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Gluing adjacent Hamming slices

OpenGoat L-meta-123075 asks for a single polynomial for CLIQUE on
edge-count intervals of arbitrary width. The construction here computes
every monotone Boolean function on each interval of fixed width. It
queries a slice on modified inputs, as required by the obstruction in
L-meta-123369.

Inputs are represented by the set of positions carrying a one. Outside
the interval the extension is zero below its first layer and one above
its last layer.
-/

namespace SliceGluing

variable {n : ℕ}

abbrev Predicate (n : ℕ) := Finset (Fin n) → Prop

def band (f : Predicate n) (a b : ℕ) (x : Finset (Fin n)) : Prop :=
  b < x.card ∨ (a ≤ x.card ∧ f x)

/-- Each vote evaluates the same circuit with one input fixed to zero. -/
noncomputable def votes (h : Predicate n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => h (x.erase i)

@[simp] theorem mem_votes (h : Predicate n) (x : Finset (Fin n)) (i : Fin n) :
    i ∈ votes h x ↔ h (x.erase i) := by
  classical
  simp [votes]

/-- One OR and a threshold of the lower circuit's deletion queries. -/
def glue (r : ℕ) (lower upper : Predicate n) (x : Finset (Fin n)) : Prop :=
  upper x ∨ n - r ≤ (votes lower x).card

theorem glue_correct (f : Predicate n) (mono : Monotone f) {a r : ℕ}
    (ha : a ≤ r) (hr : r < n) (x : Finset (Fin n)) :
    glue r (band f a r) (band f (r+1) (r+1)) x ↔ band f a (r+1) x := by
  classical
  by_cases above : r + 1 < x.card
  · exact ⟨fun _ => Or.inl above, fun _ => Or.inl (Or.inl above)⟩
  have atMost : x.card ≤ r + 1 := by omega
  have complementSize : xᶜ.card = n - x.card := by simp [Finset.card_compl]
  change (band f (r+1) (r+1) x ∨ n-r ≤ (votes (band f a r) x).card) ↔ _
  constructor
  · rintro (upper | enough)
    · rcases upper with high | ⟨floor, yes⟩
      · exact Or.inl high
      · exact Or.inr ⟨by omega, yes⟩
    · by_cases low : x.card ≤ r
      · have pos : 0 < (votes (band f a r) x).card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
        have eraseLe := Finset.card_le_card (x.erase_subset i)
        rcases (mem_votes _ _ _).mp hi with high | ⟨floor, yes⟩
        · omega
        · exact Or.inr ⟨by omega, mono (x.erase_subset i) yes⟩
      · have top : x.card = r + 1 := by omega
        apply Or.inr
        refine ⟨by omega, ?_⟩
        by_contra no
        have onlyAbsent : votes (band f a r) x ⊆ xᶜ := by
          intro i hi
          apply Finset.mem_compl.mpr
          intro present
          have weight := Finset.card_erase_add_one present
          rcases (mem_votes _ _ _).mp hi with high | ⟨_, yes⟩
          · omega
          · exact no (mono (x.erase_subset i) yes)
        have := Finset.card_le_card onlyAbsent
        omega
  · rintro (high | ⟨floor, yes⟩)
    · exact (above high).elim
    · by_cases top : r + 1 ≤ x.card
      · exact Or.inl (Or.inr ⟨top, yes⟩)
      · apply Or.inr
        have allAbsent : xᶜ ⊆ votes (band f a r) x := by
          intro i hi
          apply (mem_votes _ _ _).mpr
          rw [Finset.erase_eq_of_notMem (Finset.mem_compl.mp hi)]
          exact Or.inr ⟨floor, yes⟩
        have := Finset.card_le_card allAbsent
        omega

/-- `slices r` is a circuit for the one-layer extension at weight `r`. -/
def assemble (slices : ℕ → Predicate n) (a : ℕ) : ℕ → Predicate n
  | 0 => slices a
  | w + 1 => glue (a+w) (assemble slices a w) (slices (a+w+1))

theorem assemble_correct (f : Predicate n) (mono : Monotone f)
    (slices : ℕ → Predicate n) (a w : ℕ) (inRange : a+w ≤ n)
    (given : ∀ r, a ≤ r → r ≤ a+w → slices r = band f r r) :
    assemble slices a w = band f a (a+w) := by
  induction w with
  | zero => simpa [assemble] using given a (by omega) (by omega)
  | succ w ih =>
    have prev := ih (by omega) (fun r lo hi => given r lo (by omega))
    have upper := given (a+w+1) (by omega) (by omega)
    funext x
    apply propext
    simp only [assemble, prev, upper, Nat.add_succ]
    exact glue_correct f mono (by omega) (by omega) x

/-- A deletion query is a rewiring of one copy of the lower circuit.
The threshold can use a table of at most `n²` cells, each with one AND and
one OR. The additive allowance includes the final OR and constants. -/
def gateBudget (n s : ℕ) : ℕ → ℕ
  | 0 => s
  | w+1 => n * gateBudget n s w + s + 2*n^2 + 6

theorem gateBudget_le (n s w : ℕ) :
    gateBudget n s w ≤ (n+1)^w * (s + 2*n^2 + 6) := by
  induction w with
  | zero =>
    simp only [gateBudget, pow_zero, one_mul]
    omega
  | succ w ih =>
    let M := s + 2*n^2 + 6
    have hp : 1 ≤ (n+1)^w := Nat.one_le_pow _ _ (by omega)
    calc
      gateBudget n s (w+1) = n * gateBudget n s w + M := by simp [gateBudget, M, Nat.add_assoc]
      _ ≤ n * ((n+1)^w * M) + (n+1)^w * M :=
        Nat.add_le_add (Nat.mul_le_mul_left n ih) (by simpa using Nat.mul_le_mul_right M hp)
      _ = (n+1)^(w+1) * M := by rw [pow_succ (n+1) w]; ring

end SliceGluing
