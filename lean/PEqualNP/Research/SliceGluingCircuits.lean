import PEqualNP.Research.SliceGluing
import PEqualNP.Research.CircuitSubstitution

/-!
# Fixed-width gluing with OpenGoat circuits

The inputs can be arbitrary small circuits for the individual layers. The
construction evaluates the previous band after deleting each one input and shares
the gates for the threshold. Kardeş, Lemma 5.1 of ECCC TR26-354, gives a related
fixed-width simulation starting with an ordinary circuit for the full function.
-/

namespace SliceGluingCircuits
open SliceGluing MonotoneConstruction Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_1440 (emptyCircuit nextWire value withOutput)

def bits {n : ℕ} (x : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ x)

def Realizes {n : ℕ} (C : Circuit) (f : Predicate n) : Prop :=
  ∀ x, C.eval (List.ofFn (bits x)) = true ↔ f x

private theorem plug {X : Type*} {m n : ℕ} (input : X → Fin n → Bool) (B C : Circuit)
    (u : X → Fin m → Bool) (mono : Monotone2 C)
    (coords : ∀ i, Wired input B (fun x => u x i = true))
    (zero : Wired input B (fun _ => False)) :
    ∃ D, Ext B D C.size ∧ Wired input D (fun x => C.eval (List.ofFn (u x)) = true) := by
  choose tap live agrees using coords
  apply CircuitSubstitution.copy input B C u tap mono live _ zero
  intro x i
  have both := agrees i x
  cases hx : value B (List.ofFn (input x)) (tap i) <;> cases hu : u x i <;> simp_all

theorem fixed_width {n a w s : ℕ} (f : Predicate n) (mono : Monotone f)
    (inRange : a+w ≤ n)
    (slices : ∀ r, a ≤ r → r ≤ a+w →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ Realizes C (band f r r)) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ gateBudget n s w ∧ Realizes C (band f a (a+w)) := by
  classical
  induction w with
  | zero => simpa [gateBudget] using slices a (le_refl _) (by omega)
  | succ w ih =>
    obtain ⟨C, legal, size, spec⟩ := ih (by omega) (fun r lo hi => slices r lo (by omega))
    obtain ⟨U, UL, us, usp⟩ := slices (a+w+1) (by omega) (by omega)
    obtain ⟨B, start, constFalse⟩ := const_wire (@bits n) emptyCircuit false
    have zero := constFalse.congr (g := fun _ => False) (by simp)
    let vote (i : Fin n) (x : Finset (Fin n)) := band f a (a+w) (x.erase i)
    obtain ⟨D, copies, vw⟩ := batch (@bits n) B (univ : Finset (Fin n)) vote C.size (by
      intro i _ T pre
      let q (x : Finset (Fin n)) := bits (x.erase i)
      have coords (j : Fin n) : Wired bits T (fun x => q x j = true) := by
        by_cases eq : j = i
        · subst j; exact (zero.keep pre).congr (by simp [q,bits])
        · exact (input_wire bits T j).congr (by simp [q,bits,eq])
      obtain ⟨E, ex, ww⟩ := plug bits T C q legal coords (zero.keep pre)
      exact ⟨E,ex,ww.congr (fun x => spec (x.erase i))⟩)
    obtain ⟨V, up, wu⟩ := plug bits D U bits UL (input_wire bits D) (zero.keep copies.pre)
    obtain ⟨T, ct, wt⟩ := threshold (@bits n) V (univ : Finset (Fin n)) vote (n-(a+w))
      (fun i hi => (vw i hi).keep up.pre)
    obtain ⟨R, g, i, _, wg⟩ := or_wire ((wu.congr usp).keep ct.pre) (wt _ le_rfl)
    have all := (((start.trans copies).trans up).trans ct).trans g
    refine ⟨withOutput R i, all.legal (by simp [emptyCircuit,Monotone2]), ?_, fun x => ?_⟩
    · have total := all.size
      simp only [card_univ,Fintype.card_fin] at total
      change R.size ≤ _
      have empty : emptyCircuit.size = 0 := rfl
      rw [empty] at total
      have bound := Nat.mul_le_mul_left n size
      have thr := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 (Nat.sub_le n (a+w)))
      rw [gateBudget]
      nlinarith
    · change value R (List.ofFn (bits x)) i = true ↔ _
      rw [wg x]
      exact glue_correct f mono (by omega) (by omega) x

/-- The exponent of the resulting polynomial depends on the band width. -/
theorem fixed_width_bound {n a w s : ℕ} (f : Predicate n) (mono : Monotone f)
    (inRange : a+w ≤ n)
    (slices : ∀ r, a ≤ r → r ≤ a+w →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ Realizes C (band f r r)) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ (n+1)^w*(s+2*n^2+6) ∧ Realizes C (band f a (a+w)) := by
  obtain ⟨C,leg,b,eval⟩ := fixed_width f mono inRange slices
  exact ⟨C,leg,b.trans (gateBudget_le ..),eval⟩

end SliceGluingCircuits
