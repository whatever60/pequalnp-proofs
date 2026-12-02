import PEqualNP.Research.MonotoneConstruction

/-!
# Substituting already computed wires into a circuit

Each gate is copied once. Unavailable wire indices keep the desk evaluator's
default value, including when the designated output is unavailable. A single
previously computed false wire suffices for all such outputs.
-/

namespace CircuitSubstitution
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity MonotoneConstruction
open PEqualNP.Outside.L_lib_1440 (nextWire value wires_length)

def rename {m : ℕ} (base : ℕ) (tap : Fin m → ℕ) (i : ℕ) : ℕ :=
  if h : i < m then tap ⟨i,h⟩ else base + (i-m)

private def reindex (r : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map r⟩

private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_rename {m base : ℕ} (tap : Fin m → ℕ) (T : List Bool)
    (bits : Fin m → Bool) (len : T.length = base) (live : ∀ i, tap i < base)
    (correct : ∀ i, T.getD (tap i) false = bits i) (extra : List Bool) (i : ℕ) :
    (T ++ extra).getD (rename base tap i) false = (List.ofFn bits ++ extra).getD i false := by
  unfold rename
  split_ifs with small
  · rw [List.getD_append _ _ _ _ (by rw [len]; exact live _),
      List.getD_append _ _ _ _ (by simpa using small), correct,
      List.getD_eq_getElem _ _ (by simpa using small), List.getElem_ofFn]
  · rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by simp; omega), len]
    simp

private theorem run_rename {m base : ℕ} (tap : Fin m → ℕ) (T : List Bool)
    (bits : Fin m → Bool) (len : T.length = base) (live : ∀ i, tap i < base)
    (correct : ∀ i, T.getD (tap i) false = bits i) (gs : List Gate) (extra : List Bool) :
    ∃ out, (gs.map (reindex (rename base tap))).foldl step (T ++ extra) = T ++ out ∧
      gs.foldl step (List.ofFn bits ++ extra) = List.ofFn bits ++ out := by
  induction gs generalizing extra with
  | nil => exact ⟨extra, rfl, rfl⟩
  | cons g gs ih =>
    have one : ((reindex (rename base tap) g).inputs.map fun i => (T ++ extra).getD i false) =
        g.inputs.map fun i => (List.ofFn bits ++ extra).getD i false := by
      simp only [reindex,List.map_map]
      exact List.map_congr_left fun i _ => read_rename tap T bits len live correct extra i
    obtain ⟨out,left,right⟩ := ih (extra ++ [g.op.eval (g.inputs.map fun i =>
      (List.ofFn bits ++ extra).getD i false)])
    refine ⟨out, ?_, ?_⟩
    · simp only [List.map_cons, List.foldl_cons, step]
      rw [one]
      simpa only [reindex,List.append_assoc] using left
    · simpa only [List.foldl_cons, step, List.append_assoc] using right

/-- All fan-in-two AND/OR gates of the source retain their original truth tables. -/
theorem copy {X : Type*} {m n : ℕ} (input : X → Fin n → Bool) (B S : Circuit)
    (bits : X → Fin m → Bool) (tap : Fin m → ℕ) (mono : Monotone2 S)
    (live : ∀ i, tap i < nextWire n B)
    (correct : ∀ x i, value B (List.ofFn (input x)) (tap i) = bits x i)
    (zero : Wired input B (fun _ => False)) :
    ∃ D, Ext B D S.size ∧ Wired input D (fun x => S.eval (List.ofFn (bits x)) = true) := by
  let base := nextWire n B
  let r := rename base tap
  let D : Circuit := ⟨B.gates ++ S.gates.map (reindex r), 0⟩
  have size : D.size = B.size + S.size := by simp [D,Circuit.size]
  have build : Ext B D S.size := by
    refine ⟨⟨_,rfl⟩, size.le, ?_⟩
    intro good g member
    rcases List.mem_append.mp member with old | new
    · exact good g old
    · obtain ⟨h,mem,rfl⟩ := List.mem_map.mp new
      simpa [reindex] using mono h mem
  refine ⟨D, build, ?_⟩
  by_cases valid : S.output < m + S.size
  · have newValid : r S.output < nextWire n D := by
      dsimp [r,rename,base,nextWire]
      rw [size]
      split_ifs with isInput
      · have h := live ⟨S.output,isInput⟩
        dsimp [nextWire] at h
        omega
      · omega
    refine ⟨r S.output, newValid, fun x => ?_⟩
    let T := B.wires (List.ofFn (input x))
    have len : T.length = base := by simp [T,wires_length,base]
    obtain ⟨out,left,right⟩ := run_rename tap T (bits x) len live (correct x) S.gates []
    simp only [List.append_nil] at left right
    have wires : D.wires (List.ofFn (input x)) = T ++ out := by
      change (B.gates ++ S.gates.map (reindex r)).foldl step _ = _
      rw [List.foldl_append]
      exact left
    have src : S.wires (List.ofFn (bits x)) = List.ofFn (bits x) ++ out := right
    change ((D.wires _).getD _ false = true) ↔ ((S.wires _).getD _ false = true)
    rw [wires,src,read_rename tap T (bits x) len live (correct x) out S.output]
  · apply (zero.keep build.pre).congr
    intro x
    have short : (S.wires (List.ofFn (bits x))).length ≤ S.output := by
      simpa [wires_length,nextWire] using Nat.le_of_not_gt valid
    change False ↔ (S.wires _).getD S.output false = true
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none short]

end CircuitSubstitution
