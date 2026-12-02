import PEqualNP.Research.IncidenceInputs

/-! # A sharp accounting bound for first-order incidence proofs

For a bipartite C4-free graph, let Q contain those edges admitting a proof that
reads its line input exactly once. If r point vertices are incident to some edge,
then |Q|+r ≤ s+o+1, where s is the total number of gates and o the number of ORs.
More precisely only ORs whose point projections are incomparable are counted.
-/

namespace ReverseLinearFlow.Layout
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm ReadK
open PEqualNP.Outside.L_meta_1943.Base
open Finset PartialNeighborhoods ProjectedGates WeightedCircuit
open scoped Classical
variable {m n t : ℕ} (A : Layout m n t) (I : Fin n → Fin t → Prop) (C : Circuit)

def Computes := ∀ x y, real A C x y C.output=true ↔ ∃ p l, I p l ∧ x p=true ∧ y l=true

noncomputable def hood (l : Fin t) := univ.filter (fun p => I p l)
noncomputable def contributing := univ.filter (fun p => ∃ l, I p l)
noncomputable def singleCol (l : Fin t) := (hood I l).filter (fun p =>
  lineSingle C m (tag A) (pointWire A p) (lineWire A l)=true)

@[simp] theorem mem_hood {p : Fin n} {l : Fin t} : p∈hood I l ↔ I p l := by simp [hood]

theorem output_valid (computes : Computes A I C) (nonempty : ∃ p l, I p l) : C.output < m+C.gates.length := by
  obtain ⟨p,l,e⟩ := nonempty
  by_contra! fail
  have on := (computes (one p) (one l)).mpr ⟨p,l,e,by simp [one],by simp [one]⟩
  have no := VV_out C (List.ofFn (assign A (one p) (one l))) C.output (by simpa using fail)
  exact Bool.noConfusion (no.symm.trans on)

theorem real_gate (ao : IsAO2 m C) (x : Fin n → Bool) (y : Fin t → Bool) {j : ℕ} (hj : j<C.gates.length) :
    let M := BM A C ao
    real A C x y (m+j) = if M.isOr j then (real A C x y (M.left j) || real A C x y (M.right j))
      else (real A C x y (M.left j) && real A C x y (M.right j)) := by
  obtain ⟨a,b,mul | add⟩ := gate_shape C (fun g hg => ⟨ao.1 g hg,ao.2.2 g hg⟩) j hj
  · simpa [BM,program,mul,real] using V_and m C ao.2.1 (List.ofFn (assign A x y)) (by simp) j hj a b mul
  · simpa [BM,program,add,real] using V_or m C ao.2.1 (List.ofFn (assign A x y)) (by simp) j hj a b add

theorem real_up (ao : IsAO2 m C) (x : Fin n → Bool) (y : Fin t → Bool) (w : ℕ)
    (on : (BM A C ao).read x w=true) : real A C x y w=true := by
  let P := program C (fun g hg => ⟨ao.1 g hg,ao.2.2 g hg⟩) ao.2.1 (fun i : Fin m => some i)
  have ord : assign A x (fun _ => false)≤assign A x y := by
    intro i
    cases h : A i <;> simp [assign,h]
  have eq (z : Fin m → Bool) (i : ℕ) : P.read z i=VV C (List.ofFn z) i := by
    change VV C (List.ofFn (loadVars (fun i : Fin m => some i) z)) i=_; rw [load_id]
  rw [base_read] at on
  have val : P.read (assign A x (fun _ => false)) w=true := (eq _ _).trans on
  exact (eq _ _).symm.trans (P.mono _ _ ord w val)

theorem linear_down (ao : IsAO2 m C) (x : Fin n → Bool) (y : Fin t → Bool) (j : ℕ) (vj : j<C.gates.length)
    (pos : (part A C x y (m+j)).2=true) :
    (Program.flow (BM A C ao)).summands x (fun w => (part A C x y w).2=true) j := by
  let M := BM A C ao
  have earlier : M.left j < m+j ∧ M.right j < m+j := M.earlier j vj
  have a := first_part A C ao x y (M.left j) (by omega)
  have b := first_part A C ao x y (M.right j) (by omega)
  rw [part_gate A C ao x y vj] at pos
  change ((M.isOr j || M.read x (M.right j))=true ∧ (part A C x y (M.left j)).2=true) ∨
    ((M.isOr j || M.read x (M.left j))=true ∧ (part A C x y (M.right j)).2=true)
  change (if M.isOr j=true then (_,_) else (_,_)).2=true at pos
  dsimp only [M] at a b ⊢
  cases op : (BM A C ao).isOr j <;> simp only [M,op,Bool.false_eq_true,ite_false,ite_true,Bool.false_or,Bool.true_or,
    true_and,Bool.or_eq_true,Bool.and_eq_true_iff,a,b] at pos ⊢ <;> tauto

theorem real_transfer (ao : IsAO2 m C) (x : Fin n → Bool) (y : Fin t → Bool) (j : ℕ) (hj : j<C.gates.length)
    (z : (Program.flow (BM A C ao)).summands x (fun w => real A C x y w=true) j) : real A C x y (m+j)=true := by
  let M := BM A C ao
  change ((M.isOr j || M.read x (M.right j))=true ∧ real A C x y (M.left j)=true) ∨
    ((M.isOr j || M.read x (M.left j))=true ∧ real A C x y (M.right j)=true) at z
  rw [real_gate A C ao x y hj]
  change (if M.isOr j=true then _ else _)=true
  cases op : M.isOr j with
  | true => simpa [op] using z
  | false =>
    simp only [op,Bool.false_or] at z
    simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true_iff]
    rcases z with ⟨r,l⟩ | ⟨l,r⟩
    · exact ⟨l,real_up A C ao x y _ r⟩
    · exact ⟨real_up A C ao x y _ l,r⟩

theorem adjoint_tests (ao : IsAO2 m C) (computes : Computes A I C) :
    Tests (BM A C ao) C.output (lineWire A) (hood I) (singleCol A I C) ((contributing I).image (pointWire A)) := by
  classical
  constructor
  · intro l mem
    obtain ⟨p,_,eq⟩ := mem_image.mp mem
    exact apart A p l eq
  · intro l p hp
    have yes := (mem_filter.mp hp).2
    let D (w : ℕ) := (part A C (one p) (one l) w).2=true
    refine ⟨D,?_,?_,linear_down A C ao (one p) (one l)⟩
    · unfold lineSingle at yes
      rw [pair_list A p l,Outside.L_meta_2464.lp_eq] at yes
      exact yes
    · intro w hw on
      rcases cases_wire A hw with ⟨v,rfl⟩ | ⟨k,rfl⟩
      · simp [D,part_point] at on
      · have eq : k=l := by simpa [D,part_line,one] using on
        rw [eq]
  · intro l
    let x := outside (hood I l)
    let D (w : ℕ) := real A C x (one l) w=true
    refine ⟨D,?_,?_,real_transfer A C ao x (one l)⟩
    · intro root
      obtain ⟨p,k,e,on,onehit⟩ := (computes _ _).mp root
      have eq : k=l := by simpa [one] using onehit
      have no : p∉hood I l := by simpa [x,outside] using on
      exact no ((mem_hood I).mpr (eq ▸ e))
    · change real A C x (one l) (line A l).val=true
      rw [real_input,at_line]; simp [one]
  · rintro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨l,edge⟩ := (mem_filter.mp hp).2
    let D (i : ℕ) := real A C (one p) (one l) i ≠ real A C (fun _ => false) (one l) i
    refine ⟨D,?_,?_,?_⟩
    · intro same
      have pos := (computes (one p) (one l)).mpr ⟨p,l,edge,by simp [one],by simp [one]⟩
      obtain ⟨_,_,_,bad,_⟩ := (computes (fun _ => false) (one l)).mp (same.symm.trans pos)
      contradiction
    · intro i hi diff
      rcases cases_wire A hi with ⟨v,rfl⟩ | ⟨k,rfl⟩
      · change real A C _ _ (point A v).val≠real A C _ _ (point A v).val at diff
        rw [real_input,real_input,at_point,at_point] at diff
        have eq : v=p := by simpa [one] using diff
        rw [eq]
      · change real A C _ _ (line A k).val≠real A C _ _ (line A k).val at diff
        rw [real_input,real_input,at_line,at_line] at diff
        exact (diff rfl).elim
    · intro j hj root
      by_contra! h
      change real A C _ _ (m+j)≠real A C _ _ (m+j) at root
      apply root
      rw [real_gate A C ao _ _ hj,real_gate A C ao _ _ hj]
      have a : real A C (one p) (one l) ((BM A C ao).left j)=real A C (fun _ => false) (one l) ((BM A C ao).left j) := by simpa [D] using h.1
      have b : real A C (one p) (one l) ((BM A C ao).right j)=real A C (fun _ => false) (one l) ((BM A C ao).right j) := by simpa [D] using h.2
      rw [a,b]

theorem single_count (ao : IsAO2 m C) (computes : Computes A I C) (nonempty : ∃ p l, I p l)
    (four : ∀ l k, l≠k → (hood I l∩hood I k).card≤1) :
    (∑ l, (singleCol A I C l).card)+(contributing I).card ≤ C.size+Program.forwardCost (BM A C ao) C.size+1 := by
  have cap := count_single (BM A C ao) C.output (output_valid A I C computes nonempty) (base_inputs A C ao) _ _ _ _
    (adjoint_tests A I C ao computes) four
  rw [card_image_of_injective _ (pointWire A).injective] at cap
  exact cap

theorem single_or_count (ao : IsAO2 m C) (computes : Computes A I C) (nonempty : ∃ p l, I p l)
    (four : ∀ l k, l≠k → (hood I l∩hood I k).card≤1) :
    (∑ l, (singleCol A I C l).card)+(contributing I).card ≤ C.size+cost 0 C.gates+1 := by
  have bound := single_count A I C ao computes nonempty four
  have cap := Program.forwardCost_le (BM A C ao)
  rw [show ((BM A C ao).orGates fun _ => True).card=cost 0 C.gates from or_count C _ _ _] at cap
  change Program.forwardCost (BM A C ao) C.size≤cost 0 C.gates at cap
  omega

end ReverseLinearFlow.Layout
