import PEqualNP.Defs.TopForm
import PEqualNP.Defs.ReadK

/-! # A 65-gate circuit for the fixed-edge condition of L-meta-2082

There are 12 ordinary rows. The OR of those rows is used twice in the
distributive expansion for the exceptional row 2. Input wires 0–12 are
points and 13–25 are lines. -/

namespace PlaneWitness65

open PEqualNP PEqualNP.CircuitLowerBounds

abbrev Vertex := Fin 13

def otherRows : List Vertex := [0,1,3,4,5,6,7,8,9,10,11,12]

private def join (a b : ℕ) : Gate := ⟨.or, [a,b]⟩
private def meet (a b : ℕ) : Gate := ⟨.and, [a,b]⟩

private def pencil (p : Vertex) (start : ℕ) : List Gate :=
  let line := fun (i : Vertex) => 13 + i.val
  [join (line p) (line (p-1)), join (line (p-3)) (line (p-9)), join start (start+1)]

def circuit : Circuit :=
  let rows := otherRows.zipIdx.flatMap fun (p,i) =>
    pencil p (26+4*i) ++ [meet p.val (28+4*i)]
  let union := (List.range 11).map fun i =>
    join (if i=0 then 29 else 73+i) (33+4*i)
  ⟨rows ++ union ++ pencil 2 85 ++ [join 84 2, join 84 87, meet 88 89], 90⟩

set_option cbv.warning false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem model : circuit.size = 65 ∧ TopForm.IsAO2 26 circuit ∧
    (∀ g ∈ circuit.gates, g.inputs.Nodup) := by decide_cbv

-- These operations reduce by definition to the project's two-operand gates.
private def disj (a b : Bool) := [a,b].any id
private def conj (a b : Bool) := [a,b].all id

private theorem disj_eq (a b : Bool) : disj a b = (a || b) := by cases a <;> cases b <;> rfl
private theorem conj_eq (a b : Bool) : conj a b = (a && b) := by cases a <;> cases b <;> rfl

def hood (y : Vertex → Bool) (p : Vertex) :=
  disj (disj (y p) (y (p-1))) (disj (y (p-3)) (y (p-9)))

def row (x y : Vertex → Bool) (p : Vertex) := conj (x p) (hood y p)

def rest (x y : Vertex → Bool) :=
  otherRows.tail.foldl (fun a p => disj a (row x y p)) (row x y 0)

-- This equality symbolically evaluates the gate list on arbitrary inputs.
private theorem shape (x y : Vertex → Bool) :
    circuit.eval (List.ofFn (Fin.append x y)) =
      conj (disj (rest x y) (x 2)) (disj (rest x y) (hood y 2)) := by cbv

theorem computes (x y : Vertex → Bool) :
    circuit.eval (List.ofFn (Fin.append x y)) = (rest x y || row x y 2) := by
  rw [shape, row, conj_eq, disj_eq, disj_eq, conj_eq]
  cases rest x y <;> cases x 2 <;> cases hood y 2 <;> rfl

def incident (p l : Vertex) := p = l ∨ p = l+1 ∨ p = l+3 ∨ p = l+9

private theorem in_pencil : ∀ p l : Vertex,
    (l = p ∨ l = p-1 ∨ l = p-3 ∨ l = p-9) ↔ incident p l := by
  unfold incident
  decide

private theorem hood_true (y : Vertex → Bool) (p : Vertex) :
    hood y p = true ↔ ∃ l, incident p l ∧ y l = true := by
  simp only [hood, disj_eq, Bool.or_eq_true, ← in_pencil]
  aesop

private theorem fold_true (v : Vertex → Bool) (ps : List Vertex) (a : Bool) :
    ps.foldl (fun b p => disj b (v p)) a = true ↔ a = true ∨ ∃ p ∈ ps, v p = true := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, disj_eq, Bool.or_eq_true]
    simp [or_assoc]

private theorem rest_true (x y : Vertex → Bool) :
    rest x y = true ↔ ∃ p ∈ otherRows, row x y p = true := by
  change _ ↔ ∃ p ∈ 0 :: otherRows.tail, row x y p = true
  rw [rest, fold_true]
  simp

/-- Exactness for arbitrary simultaneous point and line assignments. -/
theorem exact_incidence (x y : Vertex → Bool) :
    circuit.eval (List.ofFn (Fin.append x y)) = true ↔
      ∃ p l, x p = true ∧ y l = true ∧ incident p l := by
  have cover : ∀ p : Vertex, p = 2 ∨ p ∈ otherRows := by decide_cbv
  rw [computes, Bool.or_eq_true, rest_true]
  simp only [row, conj_eq, Bool.and_eq_true, hood_true]
  constructor
  · rintro (⟨p,_,hx,l,inc,hy⟩ | ⟨hx,l,inc,hy⟩)
    · exact ⟨p,l,hx,hy,inc⟩
    · exact ⟨2,l,hx,hy,inc⟩
  · rintro ⟨p,l,hx,hy,inc⟩
    rcases cover p with rfl | hp
    · exact Or.inr ⟨hx,l,inc,hy⟩
    · exact Or.inl ⟨p,hp,hx,l,inc,hy⟩

theorem fixed_edge :
    ReadK.lineSingle circuit 26 (· < 13) 0 13 = false ∧
    ReadK.lineSingle circuit 26 (13 ≤ ·) 0 13 = false := by decide_cbv

private def derivative (point : Bool) (w : ℕ) : Bool :=
  let tail : List ℕ := [74,75,76,77,78,79,80,81,82,83,84,88,89]
  let first := if point then [0,29] else [13,26,28,29,30,32,35,36,59,60]
  (first ++ tail).contains w

private def base (point : Bool) := circuit.wires
  (List.ofFn fun i : Fin 26 => decide (i.val = if point then 13 else 0))

private def checkStep (point : Bool) (j : Fin circuit.gates.length) : Bool :=
  let g := circuit.gates[j]
  let a := g.inputs.getD 0 0
  let b := g.inputs.getD 1 0
  let d := derivative point
  match g.op with
  | .and => d (26+j.val) == ((base point).getD a false && d b || d a && (base point).getD b false)
  | .or => d (26+j.val) == (d a || d b)
  | _ => false

private theorem allSteps : ∀ point j, checkStep point j = true := by decide_cbv

/-- The two sensitivities in the literal desk recurrence. -/
theorem desk_sensitivities (point : Bool) : ∃ d : ℕ → Bool,
    (∀ w < 26, d w = decide (w = if point then 0 else 13)) ∧
    (∀ j g a b, circuit.gates[j]? = some g → g.inputs = [a,b] →
      (g.op = .and → d (26+j) = ((base point).getD a false && d b || d a && (base point).getD b false)) ∧
      (g.op = .or → d (26+j) = (d a || d b))) ∧ d circuit.output = false := by
  refine ⟨derivative point, ?_, ?_, ?_⟩
  · have inputs : ∀ s (i : Fin 26), derivative s i = decide (i.val = if s then 0 else 13) := by decide_cbv
    exact fun w hw => inputs point ⟨w,hw⟩
  · intro j g a b get args
    obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp get
    have step := allSteps point ⟨j,hj⟩
    constructor <;> intro op <;> simpa [checkStep,eq,args,op] using step
  · cases point <;> decide

def avoiding (x : Vertex → Bool) (l : Vertex) :=
  !(x l || x (l+1) || x (l+3) || x (l+9))

theorem pair_positive (p l : Vertex) (e : incident p l) :
    circuit.eval (List.ofFn (Fin.append (fun i => decide (i=p)) (fun i => decide (i=l)))) = true :=
  (exact_incidence _ _).mpr ⟨p,l,by simp,by simp,e⟩

theorem negative (x : Vertex → Bool) :
    circuit.eval (List.ofFn (Fin.append x (avoiding x))) = false := by
  by_contra! on
  obtain ⟨p,l,hp,hl,inc⟩ := (exact_incidence x (avoiding x)).mp (Bool.eq_true_of_ne_false on)
  rcases inc with rfl | rfl | rfl | rfl <;> simp [avoiding,hp] at hl

/-- All clauses of the desk's existence problem, parameterized by the budget. -/
def DeskWitness (s : ℕ) : Prop := ∃ C : Circuit,
  C.size ≤ s ∧ TopForm.IsAO2 26 C ∧ (∀ g ∈ C.gates, g.inputs.Nodup) ∧
  (∀ p l : Vertex, incident p l →
    C.eval (List.ofFn (Fin.append (fun i => decide (i=p)) (fun i => decide (i=l)))) = true) ∧
  (∀ x : Vertex → Bool, (∀ p, x p = false → ∃ l, incident p l ∧ avoiding x l = true) →
    C.eval (List.ofFn (Fin.append x (avoiding x))) = false) ∧
  ∀ point : Bool, ∃ d : ℕ → Bool,
    (∀ w < 26, d w = decide (w = if point then 0 else 13)) ∧
    (∀ (j : ℕ) (g : Gate) (a b : ℕ), C.gates[j]? = some g → g.inputs = [a,b] →
      let v := C.wires (List.ofFn fun i : Fin 26 => decide (i.val = if point then 13 else 0))
      (g.op = .and → d (26+j) = (v.getD a false && d b || d a && v.getD b false)) ∧
      (g.op = .or → d (26+j) = (d a || d b))) ∧ d C.output = false

theorem certified : DeskWitness 65 :=
  ⟨circuit,model.1.le,model.2.1,model.2.2,pair_positive,fun x _ => negative x,desk_sensitivities⟩

set_option cbv.maxSteps 15000000 in
/-- Precisely the lines missing point 2 force both endpoints to be reread. -/
theorem double_iff : ∀ p l : Vertex, incident p l →
    ((ReadK.lineSingle circuit 26 (fun i => decide (i < 13)) p.val (13+l.val) = false ∧
      ReadK.lineSingle circuit 26 (fun i => decide (13 ≤ i)) p.val (13+l.val) = false) ↔
      ¬ incident 2 l) := by
  unfold incident
  decide_cbv

private instance (p l : Vertex) : Decidable (incident p l) := by unfold incident; infer_instance

def doubleEdges := (Finset.univ : Finset (Vertex × Vertex)).filter fun (p,l) =>
  incident p l ∧ ReadK.lineSingle circuit 26 (fun i => decide (i < 13)) p.val (13+l.val) = false ∧
    ReadK.lineSingle circuit 26 (fun i => decide (13 ≤ i)) p.val (13+l.val) = false

private def awayEdges := (Finset.univ : Finset (Vertex × Vertex)).filter
  (fun e => incident e.1 e.2 ∧ ¬ incident 2 e.2)

private theorem away_card : awayEdges.card = 36 := by decide_cbv

theorem exactly_36 : doubleEdges.card = 36 := by
  have eq : doubleEdges = awayEdges := by
    ext ⟨p,l⟩
    simp only [doubleEdges,awayEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_congr_right (double_iff p l)
  exact (congrArg Finset.card eq).trans away_card

end PlaneWitness65
