import PEqualNP.Research.DenseCliqueOrders
import PEqualNP.Research.SparseBandCircuits

/-! # Positive fan-in-two circuits for the dense clique band

A fixed collection of vertex orders works for every permitted input weight.
The inputs use the triangular edge encoding of the OpenGoat statements.
-/

namespace DenseOrderCircuits
open Finset SimpleGraph DenseCliqueOrders MonotoneConstruction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_1440 (emptyCircuit nextWire value withOutput)
open PEqualNP.Outside.L_meta_123370 (E read_ofFn Clique)
open SparseBandCircuits (bitGraph bit_clique index index_lt)
open scoped Classical
variable {X V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] {n : ℕ}

def orderCost (v target : ℕ) := v*(v+1)+(2+v*(2*target))
def totalCost (v target orders : ℕ) := orders*orderCost v target+(orders+1)

theorem order_wire (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (r : V → ℕ) (target : ℕ) (edges : ∀ u v, u ≠ v → Wired input B (fun x => (G x).Adj u v)) :
    ∃ D, Ext B D (orderCost (Fintype.card V) target) ∧
      Wired input D (fun x => target ≤ (kept r (G x)).card) := by
  classical
  obtain ⟨T,build,w⟩ := batch input B (univ : Finset V) (fun v x => v∈kept r (G x))
    (Fintype.card V+1) (by
      intro v _ D pre
      let A := univ.filter (fun u : V => r u<r v)
      obtain ⟨D',add,ev⟩ := all_wire input D A (fun u x => (G x).Adj u v) (by
        intro u hu
        have lt := (mem_filter.mp hu).2
        exact (edges u v (fun eq => lt_irrefl _ (eq ▸ lt))).keep pre)
      refine ⟨D',add.relax (Nat.add_le_add_right (card_le_univ A) 1),ev.congr ?_⟩
      intro x
      simp [A,kept])
  obtain ⟨D,ext,count⟩ := threshold input T univ (fun v x => v∈kept r (G x)) target w
  refine ⟨D,(build.trans ext).relax (by simp [orderCost]),(count target le_rfl).congr ?_⟩
  intro x
  simp [positives]

theorem dense_circuit (input : X → Fin n → Bool) (B : Circuit) (G : X → SimpleGraph V)
    (family : Finset (V → C)) (k t : ℕ) (kt : k≤Fintype.card V)
    (perfect : MarkedClique.Perfect family (4*(t+1)))
    (edges : ∀ u v, u≠v → Wired input B (fun x => (G x).Adj u v)) :
    ∃ D, Ext B D (totalCost (Fintype.card V) (Fintype.card V-k) (family.card*2^(Fintype.card C))) ∧
      ∃ i<nextWire n D, ∀ x, (G x)ᶜ.edgeFinset.card≤k+t →
        (value D (List.ofFn (input x)) i=true ↔ SparseCliqueBand.hasClique (Fintype.card V-k) (G x)) := by
  classical
  let orders := family ×ˢ (univ : Finset (Finset C))
  let target := Fintype.card V-k
  let works (p : (V → C) × Finset C) (x : X) := target≤(kept (rank p.1 p.2) (G x)).card
  obtain ⟨T,build,w⟩ := batch input B orders works (orderCost (Fintype.card V) target) (by
    intro p _ D pre
    exact order_wire input D G _ _ (fun u v ne => (edges u v ne).keep pre))
  obtain ⟨F,ext,i,before,eval⟩ := any_wire input T orders works w
  refine ⟨F,(build.trans ext).relax (by simp [orders,target,totalCost]),i,before,?_⟩
  intro x band
  rw [eval,(dense_iff (G x) k t kt band family perfect)]
  simp [orders,works,target]

theorem official_circuit {v k t : ℕ} (kt : k≤v) (family : Finset (Fin v → C))
    (perfect : MarkedClique.Perfect family (4*(t+1))) :
    ∃ D : Circuit, Monotone2 D ∧ D.size≤totalCost v (v-k) (family.card*2^(Fintype.card C)) ∧
      ∀ x : Fin (E v) → Bool, (bitGraph x)ᶜ.edgeFinset.card≤k+t →
        (D.eval (List.ofFn x)=true ↔ Clique (v-k) x) := by
  classical
  let inp (x : Fin (E v) → Bool) := x
  have edges (u w : Fin v) (ne : u≠w) : Wired inp emptyCircuit (fun x => (bitGraph x).Adj u w) := by
    let i : Fin (E v) := ⟨index u w,index_lt ne⟩
    apply (input_wire inp emptyCircuit i).congr
    intro x
    change x i=true ↔ u≠w ∧ _
    rw [read_ofFn x (index_lt ne)]
    simp [i,ne]
  obtain ⟨D,ext,i,_,val⟩ := dense_circuit inp emptyCircuit bitGraph family k t (by simpa) perfect edges
  let F := withOutput D i
  have mono : Monotone2 D := ext.legal (by simp [Monotone2,emptyCircuit])
  refine ⟨F,mono,?_,fun x band => ?_⟩
  · simpa [F,withOutput,emptyCircuit,Circuit.size] using ext.size
  · change value D (List.ofFn (inp x)) i=true ↔ Clique (v-k) x
    simpa using (val x band).trans (bit_clique x)

theorem dense_clique_band {v k t : ℕ} (kt : k≤v) :
    let s := 4*(t+1)
    ∃ D : Circuit, Monotone2 D ∧ D.size≤totalCost v (v-k) ((2^s*(v+1))*2^(2*s)) ∧
      ∀ x : Fin (E v) → Bool, (bitGraph x)ᶜ.edgeFinset.card≤k+t →
        (D.eval (List.ofFn x)=true ↔ Clique (v-k) x) := by
  let s := 4*(t+1)
  obtain ⟨H,perfect,few⟩ := PerfectHashFamily.exists_perfect (Fin v) s (by dsimp [s]; omega)
  obtain ⟨D,mono,size,works⟩ := official_circuit kt H perfect
  simp only [Fintype.card_fin] at size few
  refine ⟨D,mono,size.trans ?_,works⟩
  unfold totalCost
  gcongr

/-- The conflict count is the number of false bits in the official encoding. -/
theorem missing_weight {v : ℕ} (x : Fin (E v) → Bool) :
    (bitGraph x)ᶜ.edgeFinset.card=(List.ofFn x).count false := by
  classical
  have comp : (bitGraph x)ᶜ=bitGraph (fun i => !(x i)) := by
    ext u w
    by_cases eq : u=w
    · subst w; simp
    · change (u≠w ∧ ¬(u≠w ∧ (List.ofFn x).getD (index u w) false=true)) ↔
        (u≠w ∧ (List.ofFn (fun i => !(x i))).getD (index u w) false=true)
      rw [read_ofFn x (index_lt eq),read_ofFn _ (index_lt eq)]
      simp [eq]
  have sameEdges : (bitGraph x)ᶜ.edgeFinset=(bitGraph (fun i => !(x i))).edgeFinset := by
    ext e
    rw [mem_edgeFinset,mem_edgeFinset,comp]
  rw [sameEdges,SparseBandCircuits.edge_weight,List.ofFn_comp' x Bool.not]
  generalize List.ofFn x=xs
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [ih]

theorem dense_clique_band_bits {v k t : ℕ} (kt : k≤v) :
    let s := 4*(t+1)
    ∃ D : Circuit, Monotone2 D ∧ D.size≤totalCost v (v-k) ((2^s*(v+1))*2^(2*s)) ∧
      ∀ x : Fin (E v) → Bool, (List.ofFn x).count false≤k+t →
        (D.eval (List.ofFn x)=true ↔ Clique (v-k) x) := by
  obtain ⟨D,mono,size,works⟩ := dense_clique_band (t := t) kt
  exact ⟨D,mono,size,fun x h => works x (by rwa [missing_weight])⟩

end DenseOrderCircuits
