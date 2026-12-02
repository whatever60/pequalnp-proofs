import PEqualNP.Research.SparseBandCircuits

/-!
# An explicit bound on sparse extended CLIQUE slices

The extension rejects below the selected edge count and accepts above it. This is
the total function appearing in L-meta-115538. For surplus parameter at most the
vertex count, the exponential factor below is exactly `2^(6*(t+1))`.
-/

namespace CliqueSliceBounds
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_1440 (nextWire value withOutput wires_length)
open PEqualNP.Outside.L_meta_123370 (E Clique on wt_on)
open MonotoneConstruction SparseBandCircuits MarkedCliqueCircuits Finset

private theorem cost_bound (v k q Z : ℕ) (kv : k ≤ v) (qv : q ≤ 4*(v+1)) (zpos : 0 < Z) :
    sparseCost v q (Z*(v+1)) k ≤ (Z*2^q)*(v+2)^8 := by
  have tcap : thresholdCost v (k-1) ≤ thresholdCost v v := by
    unfold thresholdCost
    gcongr
    omega
  have cells : cellCost v k ≤ cellCost v v := by
    unfold cellCost branchCost thresholdCost
    gcongr
  have ppos : 0 < Z*2^q := Nat.mul_pos zpos (Nat.two_pow_pos _)
  have base : v*thresholdCost v v ≤ (Z*2^q)*(v*thresholdCost v v) :=
    Nat.le_mul_of_pos_left _ ppos
  have zle : Z ≤ Z*2^q := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  calc
    _ ≤ v*thresholdCost v v +
        (Z*(v+1)*((4*(v+1)+1)*(2^q*(v+1)*cellCost v v)) + Z*(v+1) + 1) := by
      unfold sparseCost colorTableCost
      gcongr
    _ ≤ (Z*2^q)*(v*thresholdCost v v) +
        (Z*(v+1)*((4*(v+1)+1)*(2^q*(v+1)*cellCost v v)) + (Z*2^q)*(v+1) + (Z*2^q)) := by
      gcongr
      exact ppos
    _ = (Z*2^q)*(v*thresholdCost v v + (v+1)*(4*(v+1)+1)*(v+1)*cellCost v v + (v+1)+1) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      unfold thresholdCost cellCost branchCost
      unfold thresholdCost
      ring_nf
      omega

/-- A circuit with arbitrary behavior away from one layer suffices for its total extension. -/
theorem extend_at_layer {n r : ℕ} (f : (Fin n → Bool) → Prop) (C : Circuit) (mono : Monotone2 C)
    (correct : ∀ x : Fin n → Bool, (List.ofFn x).count true = r → (C.eval (List.ofFn x) = true ↔ f x)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size + (2+n*(2*(r+1)))+3 ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = true ↔
        r < (List.ofFn x).count true ∨ ((List.ofFn x).count true = r ∧ f x) := by
  classical
  let inp (x : Fin n → Bool) := x
  obtain ⟨B, add, zero⟩ := const_wire inp C false
  have old : Wired inp B (fun x => C.eval (List.ofFn x) = true) := by
    by_cases valid : C.output < nextWire n C
    · exact (show Wired inp C (fun x => C.eval (List.ofFn x) = true) from
        ⟨C.output,valid,fun _ => Iff.rfl⟩).keep add.pre
    · apply zero.congr
      intro x
      have short : (C.wires (List.ofFn x)).length ≤ C.output := by simpa [wires_length] using Nat.le_of_not_gt valid
      simp [Circuit.eval,List.getD_eq_getElem?_getD,List.getElem?_eq_none short]
  let marks (i : Fin n) (x : Fin n → Bool) := x i = true
  obtain ⟨T, ext, th⟩ := threshold inp B (univ : Finset (Fin n)) marks (r+1) (fun i _ => input_wire inp B i)
  have count (x : Fin n → Bool) : (positives univ marks x).card = (List.ofFn x).count true  := by
    rw [wt_on]
    congr 1
    ext i
    simp [positives,on,marks]
  obtain ⟨U, e, both⟩ := and_wire (th r (by omega)) (old.keep ext.pre)
  obtain ⟨V, g, i, _, out⟩ := or_wire ((th (r+1) le_rfl).keep e.pre) both
  refine ⟨withOutput V i, g.legal (e.legal (ext.legal (add.legal mono))), ?_, fun x => ?_⟩
  · have h := ((add.trans ext).trans (e.trans g)).size
    simp only [Finset.card_univ,Fintype.card_fin] at h
    change V.size ≤ _
    omega
  · change value V (List.ofFn x) i = true ↔ _
    rw [out x]
    dsimp only
    rw [count x]
    have onLayer := correct x
    by_cases eq : (List.ofFn x).count true = r
    · simp [eq,onLayer eq]
    · constructor
      · rintro (high | ⟨low,_⟩) <;> exact Or.inl (by omega)
      · rintro (high | ⟨equal,_⟩)
        · exact Or.inl (by omega)
        · contradiction

/-- The sparse theorem with the exponential and polynomial dependence separated. -/
theorem sparse_band_bound {v k t : ℕ} (hk : 2 ≤ k) (kv : k ≤ v) (tv : t ≤ v) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2^(6*(t+1))*(v+2)^8 ∧
      ∀ x : Fin (E v) → Bool, 2*(List.ofFn x).count true ≤ (k+t)*(k-1) →
        (D.eval (List.ofFn x) = true ↔ Clique k x) := by
  obtain ⟨D, mono, size, works⟩ := sparse_clique_band (v := v) (t := t) hk
  have b := cost_bound v k (2*(2*(t+1))) (2^(2*(t+1))) kv (by omega) (Nat.two_pow_pos _)
  rw [← pow_add, show 2*(t+1)+2*(2*(t+1)) = 6*(t+1) by omega] at b
  exact ⟨D,mono,size.trans b,works⟩

/-- Every sparse edge count in this range has a small monotone *total* slice. -/
theorem sparse_slice_bound {v k t r : ℕ} (hk : 2 ≤ k) (kv : k ≤ v) (tv : t ≤ v)
    (sparse : 2*r ≤ (k+t)*(k-1)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2^(6*(t+1))*(v+2)^8 + (2+E v*(2*(r+1)))+3 ∧
      ∀ x : Fin (E v) → Bool, D.eval (List.ofFn x) = true ↔
        r < (List.ofFn x).count true ∨ ((List.ofFn x).count true = r ∧ Clique k x) := by
  obtain ⟨C, M, cost, wc⟩ := sparse_band_bound hk kv tv
  obtain ⟨D, M', cost', wd⟩ := extend_at_layer (Clique k) C M (fun x weight => wc x (weight ▸ sparse))
  exact ⟨D,M',cost'.trans (by omega),wd⟩

end CliqueSliceBounds
