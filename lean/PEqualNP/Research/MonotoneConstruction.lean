import PEqualNP.Outside.L_lib_1440

/-!
# Shared monotone circuit constructions

The circuit type, evaluation, and gate count are OpenGoat's. Prefix preservation comes
from the existing straight-line construction in L-lib-1440. Keeping every named wire
live lets different pairs or thresholds use the same earlier computation.
-/

namespace MonotoneConstruction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_1440 (nextWire value appendGate appendGate_prefix appendGate_wires
  value_of_prefix nextWire_le_of_prefix wires_length value_input withOutput)
open Finset

variable {X ι : Type*} {n : ℕ}

/-- The last wire of `B` may be used as often as needed after extension. -/
def Wired (input : X → Fin n → Bool) (B : Circuit) (f : X → Prop) : Prop :=
  ∃ i < nextWire n B, ∀ x, value B (List.ofFn (input x)) i = true ↔ f x

/-- Append at most `cost` AND/OR gates of fan-in at most two. -/
structure Ext (B D : Circuit) (cost : ℕ) : Prop where
  pre : B.gates <+: D.gates
  size : D.size ≤ B.size + cost
  legal : Monotone2 B → Monotone2 D

theorem Ext.refl (B : Circuit) : Ext B B 0 := ⟨⟨[], by simp⟩, by simp, id⟩

theorem Ext.trans {B D E : Circuit} {a b : ℕ} (h : Ext B D a) (j : Ext D E b) : Ext B E (a+b) :=
  ⟨h.pre.trans j.pre, by have := h.size; have := j.size; omega, j.legal ∘ h.legal⟩

theorem Ext.relax {B D : Circuit} {a b : ℕ} (h : Ext B D a) (le : a ≤ b) : Ext B D b :=
  ⟨h.pre, by have := h.size; omega, h.legal⟩

theorem Wired.keep {input : X → Fin n → Bool} {B D : Circuit} {f : X → Prop}
    (h : Wired input B f) (pre : B.gates <+: D.gates) : Wired input D f := by
  obtain ⟨i, before, hi⟩ := h
  refine ⟨i, before.trans_le (nextWire_le_of_prefix pre), fun x => ?_⟩
  rw [value_of_prefix pre (show i < nextWire (List.ofFn (input x)).length B by simpa using before)]
  exact hi x

theorem Wired.congr {input : X → Fin n → Bool} {B : Circuit} {f g : X → Prop}
    (h : Wired input B f) (eq : ∀ x, f x ↔ g x) : Wired input B g := by
  obtain ⟨i, hi, val⟩ := h
  exact ⟨i, hi, fun x => (val x).trans (eq x)⟩

theorem input_wire (input : X → Fin n → Bool) (B : Circuit) (i : Fin n) :
    Wired input B (fun x => input x i = true) := by
  refine ⟨i.val, by dsimp [nextWire]; omega, fun x => ?_⟩
  rw [value_input B _ (by simp : i.val < (List.ofFn (input x)).length),
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem extend_gate (B : Circuit) (g : Gate)
    (legal : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    Ext B (appendGate B g) 1 := by
  refine ⟨appendGate_prefix .., by simp [appendGate, Circuit.size], ?_⟩
  intro old z mem
  rcases List.mem_append.mp mem with m | m
  · exact old z m
  · simpa using (List.mem_singleton.mp m ▸ legal)

private theorem last_value (input : X → Fin n → Bool) (B : Circuit) (g : Gate) (x : X) :
    value (appendGate B g) (List.ofFn (input x)) (nextWire n B) =
      g.op.eval (g.inputs.map (value B (List.ofFn (input x)))) := by
  unfold value
  rw [appendGate_wires, List.getD_append_right]
  · simp [wires_length, value]
  · simp [wires_length]

private theorem last_wire (input : X → Fin n → Bool) (B : Circuit) (g : Gate) (f : X → Prop)
    (eval : ∀ x, g.op.eval (g.inputs.map (value B (List.ofFn (input x)))) = true ↔ f x) :
    Wired input (appendGate B g) f := by
  refine ⟨nextWire n B, by simp [nextWire, appendGate, Circuit.size], fun x => ?_⟩
  rw [last_value]
  exact eval x

theorem const_wire (input : X → Fin n → Bool) (B : Circuit) (v : Bool) :
    ∃ D, Ext B D 1 ∧ Wired input D (fun _ => v = true) := by
  cases v with
  | false =>
    let g : Gate := ⟨.or, []⟩
    exact ⟨appendGate B g, extend_gate B g (by simp [g]), last_wire input B g _ (by simp [g, GateOp.eval])⟩
  | true =>
    let g : Gate := ⟨.and, []⟩
    exact ⟨appendGate B g, extend_gate B g (by simp [g]), last_wire input B g _ (by simp [g, GateOp.eval])⟩

theorem and_wire {input : X → Fin n → Bool} {B : Circuit} {f g : X → Prop}
    (left : Wired input B f) (right : Wired input B g) :
    ∃ D, Ext B D 1 ∧ Wired input D (fun x => f x ∧ g x) := by
  obtain ⟨i, _, fi⟩ := left
  obtain ⟨j, _, gj⟩ := right
  let z : Gate := ⟨.and, [i,j]⟩
  refine ⟨appendGate B z, extend_gate B z (by simp [z]), last_wire input B z _ ?_⟩
  intro x
  simp [z, GateOp.eval, fi, gj]

theorem or_wire {input : X → Fin n → Bool} {B : Circuit} {f g : X → Prop}
    (left : Wired input B f) (right : Wired input B g) :
    ∃ D, Ext B D 1 ∧ Wired input D (fun x => f x ∨ g x) := by
  obtain ⟨i, _, fi⟩ := left
  obtain ⟨j, _, gj⟩ := right
  let z : Gate := ⟨.or, [i,j]⟩
  refine ⟨appendGate B z, extend_gate B z (by simp [z]), last_wire input B z _ ?_⟩
  intro x
  simp [z, GateOp.eval, fi, gj]

/-- Compile a finite family into one net, retaining all outputs and all earlier wires. -/
theorem batch (input : X → Fin n → Bool) (B : Circuit) (I : Finset ι) (f : ι → X → Prop) (b : ℕ)
    (one : ∀ i ∈ I, ∀ D : Circuit, B.gates <+: D.gates → ∃ E, Ext D E b ∧ Wired input E (f i)) :
    ∃ E, Ext B E (I.card*b) ∧ ∀ i ∈ I, Wired input E (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨B, by simpa using Ext.refl B, by simp⟩
  | @insert i I fresh ih =>
    obtain ⟨D, old, wires⟩ := ih (fun j hj => one j (mem_insert_of_mem hj))
    obtain ⟨E, ext, wire⟩ := one i (mem_insert_self ..) D old.pre
    refine ⟨E, (old.trans ext).relax (by rw [card_insert_of_notMem fresh, Nat.add_mul]; omega), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | inOld
    · exact wire
    · exact (wires j inOld).keep ext.pre

/-- Combine a family using a binary tree or a chain. This bound counts the empty-case constant. -/
theorem all_wire (input : X → Fin n → Bool) (B : Circuit) (I : Finset ι) (f : ι → X → Prop)
    (given : ∀ i ∈ I, Wired input B (f i)) :
    ∃ E, Ext B E (I.card+1) ∧ Wired input E (fun x => ∀ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨D, ext, w⟩ := const_wire input B true
    exact ⟨D, by simpa using ext, w.congr (by simp)⟩
  | @insert i I fresh ih =>
    obtain ⟨D, ext, w⟩ := ih (fun j hj => given j (mem_insert_of_mem hj))
    obtain ⟨E, add, w'⟩ := and_wire ((given i (mem_insert_self ..)).keep ext.pre) w
    exact ⟨E, (ext.trans add).relax (by simp [fresh]), w'.congr (by simp)⟩

theorem any_wire (input : X → Fin n → Bool) (B : Circuit) (I : Finset ι) (f : ι → X → Prop)
    (given : ∀ i ∈ I, Wired input B (f i)) :
    ∃ E, Ext B E (I.card+1) ∧ Wired input E (fun x => ∃ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨D, ext, w⟩ := const_wire input B false
    exact ⟨D, by simpa using ext, w.congr (by simp)⟩
  | @insert i I fresh ih =>
    obtain ⟨D, ext, w⟩ := ih (fun j hj => given j (mem_insert_of_mem hj))
    obtain ⟨E, add, w'⟩ := or_wire ((given i (mem_insert_self ..)).keep ext.pre) w
    exact ⟨E, (ext.trans add).relax (by simp [fresh]), w'.congr (by simp)⟩

open scoped Classical in
noncomputable def positives (I : Finset ι) (f : ι → X → Prop) (x : X) := I.filter fun i => f i x

theorem threshold (input : X → Fin n → Bool) (B : Circuit) (I : Finset ι) (f : ι → X → Prop)
    (K : ℕ) (given : ∀ i ∈ I, Wired input B (f i)) :
    ∃ D, Ext B D (2+I.card*(2*K)) ∧ ∀ p ≤ K, Wired input D (fun x => p ≤ (positives I f x).card) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨D, e, zero⟩ := const_wire input B false
    obtain ⟨E, add, one⟩ := const_wire input D true
    refine ⟨E, (e.trans add).relax (by simp), fun p _ => ?_⟩
    cases p with
    | zero => exact one.congr (by simp)
    | succ p => exact (zero.keep add.pre).congr (by simp [positives])
  | @insert i I fresh ih =>
    obtain ⟨D, ext, old⟩ := ih (fun j hj => given j (mem_insert_of_mem hj))
    let targets := fun p (x : X) => p+1 ≤ (positives (insert i I) f x).card
    have step : ∀ p ∈ range K, ∀ E : Circuit, D.gates <+: E.gates →
        ∃ F, Ext E F 2 ∧ Wired input F (targets p) := by
      intro p hp E pre
      have small := mem_range.mp hp
      obtain ⟨F, a, w⟩ := and_wire ((given i (mem_insert_self ..)).keep (ext.pre.trans pre))
        ((old p (by omega)).keep pre)
      obtain ⟨H, b, z⟩ := or_wire (((old (p+1) (by omega)).keep pre).keep a.pre) w
      refine ⟨H, a.trans b, z.congr (fun x => ?_)⟩
      by_cases yes : f i x
      · simp [targets, positives, Finset.filter_insert, yes, fresh] at *
        omega
      · simp [targets, positives, Finset.filter_insert, yes]
    obtain ⟨E, added, ws⟩ := batch input D (range K) targets 2 step
    refine ⟨E, (ext.trans added).relax (by simp [fresh, Nat.add_mul]; omega), fun p hp => ?_⟩
    cases p with
    | zero => exact ((old 0 (Nat.zero_le _)).keep added.pre).congr (by simp)
    | succ p => exact ws p (mem_range.mpr (by omega))

end MonotoneConstruction
