import PEqualNP.Research.MarkedClique
import PEqualNP.Research.MonotoneConstruction
import PEqualNP.Research.SparseCliqueBand

/-!
# Gate counts for the marked-clique computation

We compile the recurrence into the project's actual AND/OR circuits of fan-in two.
The subsets of colors are processed by cardinality. Every output in a preceding
layer is available to every vertex and edge in the next layer.
-/

namespace MarkedCliqueCircuits
open Finset SimpleGraph MarkedClique MonotoneConstruction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] {n : ℕ}

def thresholdCost (v k : ℕ) := 2 + v*(2*k)
def branchCost (v k : ℕ) := thresholdCost v k + (k+1) + (k+2)
def cellCost (v k : ℕ) := thresholdCost v k + v*branchCost v k + v*v*2 + (v*v+1) + 1

def colorTableCost (v q k : ℕ) := (q+1)*(2^q*(k+1)*cellCost v k)

theorem count_marks (input : X → Fin n → Bool) (B : Circuit) (A : X → Finset V)
    (S : Finset V) (k : ℕ) (mark : ∀ u, Wired input B (fun x => u ∈ A x)) :
    ∃ D, Ext B D (thresholdCost (Fintype.card V) k) ∧
      ∀ p ≤ k, Wired input D (fun x => p ≤ ((A x) ∩ S).card) := by
  classical
  obtain ⟨D, e, tab⟩ := threshold input B S (fun u x => u ∈ A x) k (fun u _ => mark u)
  refine ⟨D, e.relax (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ S)) _), fun p hp => ?_⟩
  apply (tab p hp).congr
  intro x
  have eq : positives S (fun u x => u ∈ A x) x = (A x) ∩ S := by
    ext u
    simp [positives, and_comm]
  rw [eq]

private theorem one_branch (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (A : X → Finset V) (h : V → C) (I : Finset C) (k p : ℕ) (pk : p ≤ k)
    (u : V) (mark : ∀ z, Wired input B (fun x => z ∈ A x))
    (children : ∀ b ≤ k, Wired input B (fun x => score (G x) (A x) h (I.erase (h u)) b)) :
    ∃ D, Ext B D (branchCost (Fintype.card V) k) ∧ Wired input D
      (fun x => score (G x) (A x) h (I.erase (h u)) (p-((fiber (A x) h (h u)).erase u).card)) := by
  classical
  let S : Finset V := univ.filter fun z => z ≠ u ∧ h z = h u
  obtain ⟨D, init, counts⟩ := count_marks input B A S k mark
  have eq (x : X) : A x ∩ S = (fiber (A x) h (h u)).erase u := by
    ext z
    simp [S, and_assoc, and_left_comm, and_comm]
  let term (b : ℕ) (x : X) := b ≤ ((fiber (A x) h (h u)).erase u).card ∧
    score (G x) (A x) h (I.erase (h u)) (p-b)
  obtain ⟨E, added, terms⟩ := batch input D (range (p+1)) term 1 (by
    intro b hb E pre
    have bp := mem_range.mp hb
    exact and_wire (((counts b (by omega)).congr (fun x => by rw [eq])).keep pre)
      ((children (p-b) (by omega)).keep (init.pre.trans pre)))
  obtain ⟨F, sum, w⟩ := any_wire input E (range (p+1)) term terms
  refine ⟨F, ((init.trans added).trans sum).relax (by simp [branchCost]; omega), w.congr (fun x => ?_)⟩
  rw [branch_iff]
  simp [term]

private theorem one_cell (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (A : X → Finset V) (h : V → C) (I : Finset C) (k p : ℕ) (pk : p ≤ k)
    (mark : ∀ u, Wired input B (fun x => u ∈ A x))
    (edge : ∀ u v, u ≠ v → Wired input B (fun x => (G x).Adj u v))
    (children : ∀ c ∈ I, ∀ b ≤ k, Wired input B (fun x => score (G x) (A x) h (I.erase c) b)) :
    ∃ D, Ext B D (cellCost (Fintype.card V) k) ∧ Wired input D (fun x => score (G x) (A x) h I p) := by
  classical
  let S : Finset V := univ.filter fun u => h u ∈ I
  have smem (u : V) : u ∈ S ↔ h u ∈ I := by simp [S]
  let P : Finset (V × V) := univ.filter fun z => h z.1 ∈ I ∧ h z.2 ∈ I ∧ z.1 ≠ z.2
  have pmem (u v : V) : (u,v) ∈ P ↔ h u ∈ I ∧ h v ∈ I ∧ u ≠ v := by simp [P]
  let branch (u : V) (x : X) := score (G x) (A x) h (I.erase (h u))
    (p - ((fiber (A x) h (h u)).erase u).card)
  let clause (z : V × V) (x : X) := (G x).Adj z.1 z.2 ∨ branch z.1 x ∨ branch z.2 x
  obtain ⟨D, e, counts⟩ := count_marks input B A S k mark
  have countWire : Wired input D (fun x => p ≤ (marks (A x) h I).card) := (counts p pk).congr (by
    intro x
    have eq : A x ∩ S = marks (A x) h I := by ext u; simp [smem]
    rw [eq])
  obtain ⟨E, e', branches⟩ := batch input D S branch (branchCost (Fintype.card V) k) (by
    intro u hu D' pre
    have full := e.pre.trans pre
    exact one_branch input D' G A h I k p pk u (fun z => (mark z).keep full)
      (fun b hb => (children _ ((smem u).mp hu) b hb).keep full))
  obtain ⟨F, e'', clauses⟩ := batch input E P clause 2 (by
    rintro ⟨u,v⟩ hz E' pre
    obtain ⟨hu, hv, ne⟩ := (pmem u v).mp hz
    obtain ⟨T, one, either⟩ := or_wire ((branches u ((smem u).mpr hu)).keep pre)
      ((branches v ((smem v).mpr hv)).keep pre)
    obtain ⟨U, two, w⟩ := or_wire ((edge u v ne).keep (((e.pre.trans e'.pre).trans pre).trans one.pre)) either
    exact ⟨U, one.trans two, w⟩)
  obtain ⟨H, combine, ws⟩ := all_wire input F P clause clauses
  obtain ⟨J, last, out⟩ := and_wire (countWire.keep ((e'.pre.trans e''.pre).trans combine.pre)) ws
  have sc : S.card ≤ Fintype.card V := card_le_univ S
  have pc : P.card ≤ Fintype.card V * Fintype.card V := by simpa using card_le_univ P
  have budget := (((e.trans e').trans e'').trans combine).trans last
  refine ⟨J, budget.relax (by dsimp [cellCost]; have := Nat.mul_le_mul_right (branchCost (Fintype.card V) k) sc; omega), ?_⟩
  apply out.congr
  intro x
  rw [score_step]
  refine and_congr_right (fun _ => ⟨fun all u v hu hv uv => all (u,v) ((pmem u v).mpr ⟨hu, hv, uv⟩), ?_⟩)
  intro all z mem
  rcases z with ⟨u,v⟩
  exact all u v ((pmem u v).mp mem).1 ((pmem u v).mp mem).2.1 ((pmem u v).mp mem).2.2

/-- The table shares every previously built entry across all later entries. -/
theorem color_table (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (A : X → Finset V) (h : V → C) (k : ℕ)
    (mark : ∀ u, Wired input B (fun x => u ∈ A x))
    (edge : ∀ u v, u ≠ v → Wired input B (fun x => (G x).Adj u v)) :
    ∃ D, Ext B D (colorTableCost (Fintype.card V) (Fintype.card C) k) ∧
      ∀ I : Finset C, ∀ p ≤ k, Wired input D (fun x => score (G x) (A x) h I p) := by
  classical
  let layer := 2^(Fintype.card C)*(k+1)*cellCost (Fintype.card V) k
  have build (j : ℕ) : ∃ D, Ext B D (j*layer) ∧ ∀ I : Finset C, I.card < j → ∀ p ≤ k,
      Wired input D (fun x => score (G x) (A x) h I p) := by
    induction j with
    | zero => exact ⟨B, by simpa using Ext.refl B, by simp⟩
    | succ j ih =>
      obtain ⟨D, built, old⟩ := ih
      let pairs := (univ.filter (fun I : Finset C => I.card = j)) ×ˢ range (k+1)
      let pred (z : Finset C × ℕ) (x : X) := score (G x) (A x) h z.1 z.2
      obtain ⟨E, extra, ws⟩ := batch input D pairs pred (cellCost (Fintype.card V) k) (by
        rintro ⟨I, p⟩ hp T pre
        obtain ⟨mem, hp'⟩ := mem_product.mp hp
        have size : I.card = j := (mem_filter.mp mem).2
        have bound := mem_range.mp hp'
        have full := built.pre.trans pre
        exact one_cell input T G A h I k p (by omega) (fun u => (mark u).keep full)
          (fun u v ne => (edge u v ne).keep full) (fun c hc b hb =>
            (old (I.erase c) (by have := card_erase_add_one hc; omega) b hb).keep pre))
      have cap : pairs.card ≤ 2^(Fintype.card C)*(k+1) := by
        dsimp [pairs]
        rw [card_product, card_range]
        exact Nat.mul_le_mul_right _ (by simpa using card_le_univ (univ.filter (fun I : Finset C => I.card = j)))
      refine ⟨E, (built.trans extra).relax (by rw [Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _), ?_⟩
      intro I size p hp
      by_cases earlier : I.card < j
      · exact (old I earlier p hp).keep extra.pre
      · exact ws (I,p) (by simp [pairs]; omega)
  obtain ⟨D, ext, wires⟩ := build (Fintype.card C + 1)
  exact ⟨D, ext, fun I => wires I (by have := card_le_univ I; omega)⟩

/-- One physical output for the conjunction of all hashes, with exactly the same circuit
on every input whose mark count lies in the stated promise. -/
theorem marked_circuit (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (A : X → Finset V) (family : Finset (V → C)) (k t : ℕ)
    (perfect : Perfect family (2*(t+1)))
    (mark : ∀ u, Wired input B (fun x => u ∈ A x))
    (edge : ∀ u v, u ≠ v → Wired input B (fun x => (G x).Adj u v)) :
    ∃ D, Ext B D (family.card * colorTableCost (Fintype.card V) (Fintype.card C) k + family.card + 1) ∧
      ∃ i < PEqualNP.Outside.L_lib_1440.nextWire n D, ∀ x, (A x).card ≤ k+t →
        (PEqualNP.Outside.L_lib_1440.value D (List.ofFn (input x)) i = true ↔ HasMarkedClique (G x) (A x) k) := by
  classical
  let result (h : V → C) (x : X) := score (G x) (A x) h univ k
  obtain ⟨E, ext, ws⟩ := batch input B family result (colorTableCost (Fintype.card V) (Fintype.card C) k) (by
    intro h _ T pre
    obtain ⟨D, e, tab⟩ := color_table input T G A h k (fun u => (mark u).keep pre)
      (fun u v ne => (edge u v ne).keep pre)
    exact ⟨D, e, tab univ k le_rfl⟩)
  obtain ⟨F, add, i, valid, eval⟩ := all_wire input E family result ws
  exact ⟨F, (ext.trans add).relax (by omega), i, valid, fun x few => (eval x).trans
    (perfect_score_iff (G x) (A x) k t family perfect few)⟩

end MarkedCliqueCircuits
