import PEqualNP.Research.ResidualGraph

/-!
# Reading the remaining products in a restricted circuit

Each wire is a disjunction of live vertex inputs, a possible constant, and
surviving product gates. Earlier rewired products are copied or zeroed.
-/

namespace InnerAndRestriction
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open EdgeOwnership CleanedNonEdge Finset
open scoped Classical

structure Restricted (n : ℕ) where
  graph : SimpleGraph (Fin n)
  circuit : Circuit
  anchors : Finset (Fin n)
  binary : IsAO2 n circuit
  independent : Independent graph anchors
  frozen : ∀ j < circuit.gates.length, Inner n circuit j → (gateAt circuit j).op = GateOp.and →
    ∃ b : Bool, ∀ x, Compatible graph anchors x → wireVal n circuit (opnd circuit j 0) x = b

namespace Restricted
variable {n : ℕ} (R : Restricted n)

noncomputable def bit (j : ℕ) : Bool :=
  wireVal n R.circuit (opnd R.circuit j 0) (fixInput R.graph R.anchors (fun _ => false))

theorem bit_value {j : ℕ} (valid : j < R.circuit.gates.length) (inner : Inner n R.circuit j)
    (mul : (gateAt R.circuit j).op = GateOp.and) (x : Fin n → Bool) :
    wireVal n R.circuit (opnd R.circuit j 0) (fixInput R.graph R.anchors x) = R.bit j := by
  obtain ⟨b,h⟩ := R.frozen j valid inner mul
  exact (h _ (fix_compatible _ _ R.independent x)).trans
    (h _ (fix_compatible _ _ R.independent (fun _ => false))).symm

noncomputable def instr (j : ℕ) : Gate :=
  if j < R.circuit.gates.length then
    if Inner n R.circuit j ∧ (gateAt R.circuit j).op = GateOp.and then
      ⟨.or, if R.bit j then [opnd R.circuit j 1] else []⟩
    else gateAt R.circuit j
  else ⟨.or,[]⟩

theorem original_source {j w : ℕ} (mem : w ∈ (R.instr j).inputs) :
    j < R.circuit.gates.length ∧ ∃ b : Fin 2, opnd R.circuit j b = w := by
  unfold instr at mem
  split_ifs at mem with good inner bit
  · exact ⟨good,1,(List.mem_singleton.mp mem).symm⟩
  · simp at mem
  · rw [LeafBound.ao_inputs R.binary good] at mem
    rcases List.mem_cons.mp mem with left | right
    · exact ⟨good,0,left.symm⟩
    · exact ⟨good,1,(List.mem_singleton.mp right).symm⟩
  · simp at mem

theorem back (j w : ℕ) (mem : w ∈ (R.instr j).inputs) : w < n+j := by
  obtain ⟨valid,b,rfl⟩ := R.original_source mem
  exact LeafBound.opnd_lt R.binary valid b

theorem algebra (j : ℕ) : (R.instr j).op = GateOp.and ∨ (R.instr j).op = GateOp.or := by
  by_cases valid : j < R.circuit.gates.length
  · by_cases inner : Inner n R.circuit j ∧ (gateAt R.circuit j).op = GateOp.and
    · simp [instr,valid,inner]
    · simpa [instr,valid,inner] using LeafBound.ao_op R.binary valid
  · simp [instr,valid]

theorem arity (j : ℕ) : (R.instr j).inputs.length ≤ 2 := by
  by_cases valid : j < R.circuit.gates.length
  · by_cases inner : Inner n R.circuit j ∧ (gateAt R.circuit j).op = GateOp.and
    · cases hb : R.bit j <;> simp [instr,valid,inner,hb]
    · simp [instr,valid,inner,LeafBound.ao_inputs R.binary valid]
  · simp [instr,valid]

theorem survivor {j : ℕ} (op : (R.instr j).op = GateOp.and) :
    j < R.circuit.gates.length ∧ ¬ Inner n R.circuit j ∧ (gateAt R.circuit j).op = GateOp.and := by
  by_cases valid : j < R.circuit.gates.length
  · by_cases inner : Inner n R.circuit j ∧ (gateAt R.circuit j).op = GateOp.and
    · simp [instr,valid,inner] at op
    · have mul : (gateAt R.circuit j).op = GateOp.and := by simpa [instr,valid,inner] using op
      exact ⟨valid,fun h => inner ⟨h,mul⟩,mul⟩
  · simp [instr,valid] at op

theorem alias_arity {j : ℕ} (valid : j < R.circuit.gates.length) (inner : Inner n R.circuit j)
    (mul : (gateAt R.circuit j).op = GateOp.and) : (R.instr j).inputs.length ≤ 1 := by
  cases hb : R.bit j <;> simp [instr,valid,inner,mul,hb]

inductive Token (n : ℕ)
  | one
  | vertex (v : Fin n)
  | product (j : ℕ)
  deriving DecidableEq

noncomputable def source (u : Fin n) : Finset (Token n) :=
  if u ∈ R.anchors then {.one} else if Free R.graph R.anchors u then {.vertex u} else ∅

noncomputable def tokens (w : ℕ) : Finset (Token n) :=
  if h : w < n then R.source ⟨w,h⟩
  else
    let j := w-n
    if (R.instr j).op = GateOp.and then {.product j}
    else (R.instr j).inputs.toFinset.biUnion fun u =>
      if lt : u<w then tokens u else ∅
termination_by w

@[simp] theorem tokens_input (u : Fin n) : R.tokens u = R.source u := by
  rw [tokens]; simp [u.2]

@[simp] theorem tokens_product {j : ℕ} (mul : (R.instr j).op = GateOp.and) :
    R.tokens (n+j) = {.product j} := by
  rw [tokens]
  simp [mul]

theorem mem_tokens_sum {j : ℕ} (add : (R.instr j).op = GateOp.or) (t : Token n) :
    t ∈ R.tokens (n+j) ↔ ∃ u ∈ (R.instr j).inputs, t ∈ R.tokens u := by
  rw [tokens]
  simp only [dif_neg (by omega : ¬n+j<n),Nat.add_sub_cancel_left,add,
    reduceCtorEq,↓reduceIte,mem_biUnion,List.mem_toFinset]
  constructor
  · rintro ⟨u,mem,h⟩
    exact ⟨u,mem,by simpa [R.back j u mem] using h⟩
  · rintro ⟨u,mem,h⟩
    exact ⟨u,mem,by simpa [R.back j u mem] using h⟩

noncomputable def meaning (x : Fin n → Bool) : Token n → Bool
  | .one => true
  | .vertex v => x v
  | .product j => gateVal n R.circuit j (fixInput R.graph R.anchors x)

private theorem input_meaning (u : Fin n) (x : Fin n → Bool) :
    fixInput R.graph R.anchors x u = true ↔ ∃ t ∈ R.source u, R.meaning x t = true := by
  by_cases anchor : u ∈ R.anchors <;> by_cases free : Free R.graph R.anchors u <;>
    simp [fixInput,source,anchor,free,meaning]

private theorem sum_value {j : ℕ} (valid : j < R.circuit.gates.length) (add : (R.instr j).op = GateOp.or)
    (x : Fin n → Bool) :
    gateVal n R.circuit j (fixInput R.graph R.anchors x) = true ↔
      ∃ u ∈ (R.instr j).inputs, wireVal n R.circuit u (fixInput R.graph R.anchors x) = true := by
  rw [FoldProg.gate_eq R.circuit R.binary j valid _]
  rcases LeafBound.ao_op R.binary valid with mul | plus
  · have inner : Inner n R.circuit j := by
      by_contra no
      simp [instr,valid,no,mul] at add
    rw [R.bit_value valid inner mul x]
    cases hb : R.bit j <;> simp [FoldProg.opv,FoldProg.isA,mul,instr,valid,inner,hb]
  · simp [FoldProg.opv,FoldProg.isA,plus,instr,valid,LeafBound.ao_inputs R.binary valid]

theorem correct (w : ℕ) (x : Fin n → Bool) :
    wireVal n R.circuit w (fixInput R.graph R.anchors x) = true ↔
      ∃ t ∈ R.tokens w, R.meaning x t = true := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases inp : w<n
  · rw [FoldProg.wireVal_lt R.circuit w inp]
    exact (R.input_meaning ⟨w,inp⟩ x).trans (by rw [← R.tokens_input ⟨w,inp⟩])
  let j := w-n
  have eq : w=n+j := by dsimp [j]; omega
  by_cases valid : j<R.circuit.gates.length
  · rcases R.algebra j with prod | plus
    · rw [eq,R.tokens_product prod]
      simp [meaning,gateVal,wireVal]
    · rw [eq]
      change (gateVal n R.circuit j _ = true) ↔ _
      rw [R.sum_value valid plus x]
      constructor
      · rintro ⟨u,mem,on⟩
        obtain ⟨t,ht,ev⟩ := (ih u (eq ▸ R.back j u mem)).mp on
        exact ⟨t,(R.mem_tokens_sum plus t).mpr ⟨u,mem,ht⟩,ev⟩
      · rintro ⟨t,mem,ev⟩
        obtain ⟨u,hu,ht⟩ := (R.mem_tokens_sum plus t).mp mem
        exact ⟨u,hu,(ih u (eq ▸ R.back j u hu)).mpr ⟨t,ht,ev⟩⟩
  · have outside : (R.instr j) = ⟨.or,[]⟩ := by simp [instr,valid]
    have off : wireVal n R.circuit w (fixInput R.graph R.anchors x) = false := by
      unfold wireVal
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
      · rfl
      · unfold Circuit.wires; rw [FoldProg.wires_length,List.length_ofFn]; omega
    rw [off,eq]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro t
    have sum := R.mem_tokens_sum (j := j) (by rw [outside]) t
    simp [outside] at sum
    simp [sum]

private theorem source_not_product (u : Fin n) (j : ℕ) : Token.product j ∉ R.source u := by
  unfold source
  split_ifs <;> simp

theorem product_instr (w j : ℕ) (h : Token.product j ∈ R.tokens w) :
    (R.instr j).op = GateOp.and := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases inp : w<n
  · have eq : R.tokens w = R.source ⟨w,inp⟩ := R.tokens_input ⟨w,inp⟩
    rw [eq] at h
    exact (R.source_not_product _ j h).elim
  let k := w-n
  have eq : w=n+k := by dsimp [k]; omega
  rw [eq] at h
  rcases R.algebra k with mul | plus
  · rw [R.tokens_product mul,mem_singleton] at h
    have same : j=k := Token.product.inj h
    exact same ▸ mul
  · obtain ⟨i,hi,mem⟩ := (R.mem_tokens_sum plus _).mp h
    exact ih i (eq ▸ R.back k i hi) mem

private theorem inner_plain (w j : ℕ) (low : w<n ∨ Inner n R.circuit (w-n)) :
    Token.product j ∉ R.tokens w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases inp : w<n
  · have eq : R.tokens w = R.source ⟨w,inp⟩ := R.tokens_input ⟨w,inp⟩
    rw [eq]; exact R.source_not_product _ j
  let k := w-n
  have eq : w=n+k := by dsimp [k]; omega
  have ki : Inner n R.circuit k := low.resolve_left inp
  rcases R.algebra k with mul | plus
  · exact ((R.survivor mul).2.1 ki).elim
  · rw [eq,R.mem_tokens_sum plus]
    rintro ⟨u,mem,inherited⟩
    obtain ⟨valid,b,source⟩ := R.original_source mem
    apply ih u (eq ▸ R.back k u mem) _ inherited
    by_cases input : u<n
    · exact Or.inl input
    · exact Or.inr (parent_inner R.binary valid b (source.trans (by omega)) (Or.inl ki))

theorem operand_plain {k : ℕ} (mul : (R.instr k).op = GateOp.and) (b : Fin 2) (j : ℕ) :
    Token.product j ∉ R.tokens (opnd R.circuit k b) := by
  apply R.inner_plain
  by_cases inp : opnd R.circuit k b < n
  · exact Or.inl inp
  · exact Or.inr (parent_inner R.binary (R.survivor mul).1 b (by omega) (Or.inr (R.survivor mul).2.2))

noncomputable def support (w : ℕ) : Finset (Fin n) := univ.filter fun v => Token.vertex v ∈ R.tokens w

@[simp] theorem mem_support (w : ℕ) (v : Fin n) : v ∈ R.support w ↔ Token.vertex v ∈ R.tokens w := by
  simp [support]

theorem input_support {w : ℕ} (inp : w<n) : (R.support w).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  have h1 := (R.mem_support _ _).mp hu
  have h2 := (R.mem_support _ _).mp hv
  have rwIn : R.tokens w = R.source ⟨w,inp⟩ := R.tokens_input ⟨w,inp⟩
  rw [rwIn] at h1 h2
  unfold source at h1 h2
  split_ifs at h1 h2 <;> simp_all

theorem nonsum_support (k : ℕ) (op : (R.instr k).op ≠ GateOp.or) : R.support (n+k) = ∅ := by
  have prod := (R.algebra k).resolve_right op
  ext v
  simp [R.tokens_product prod]

noncomputable def outputProducts : Finset ℕ :=
  (range R.circuit.gates.length).filter fun j => Token.product j ∈ R.tokens R.circuit.output

theorem mem_output (j : ℕ) : j ∈ R.outputProducts ↔ Token.product j ∈ R.tokens R.circuit.output := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_range.mpr (R.survivor (R.product_instr _ _ h)).1,h⟩

/-- Equality of the output on the inputs surviving the restriction. -/
def CorrectOnRestriction := ∀ x, Compatible R.graph R.anchors x →
  circuitFun n R.circuit x=graphFun R.graph ∅ x

theorem correct_on_of_global (computes : circuitFun n R.circuit = graphFun R.graph ∅) : R.CorrectOnRestriction :=
  fun x _ => congrFun computes x

theorem output_correct_on (computes : R.CorrectOnRestriction) (x : Fin n → Bool) :
    (∃ t ∈ R.tokens R.circuit.output, R.meaning x t = true) ↔
      graphFun (residual R.graph R.anchors) ∅ x = true := by
  rw [← R.correct,← fixes_graph _ _ R.independent]
  have eq := computes _ (fix_compatible _ _ R.independent x)
  change R.circuit.eval _ = _ at eq
  change R.circuit.eval _ = true ↔ _
  rw [eq]

theorem output_correct (computes : circuitFun n R.circuit = graphFun R.graph ∅) (x : Fin n → Bool) :
    (∃ t ∈ R.tokens R.circuit.output, R.meaning x t = true) ↔
      graphFun (residual R.graph R.anchors) ∅ x = true :=
  R.output_correct_on (R.correct_on_of_global computes) x

theorem pair_graph (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (u v : Fin n) :
    graphFun H ∅ (pairInput u v) = true ↔ H.Adj u v := by
  rw [FoldProg.graphFun_empty]
  simp only [pairInput,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,e,ha,hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (e.ne rfl).elim
    · exact e
    · exact e.symm
    · exact (e.ne rfl).elim
  · exact fun e => ⟨u,v,e,Or.inl rfl,Or.inr rfl⟩

/-- A product present at the output implies the residual graph function on
every input, including inputs with zero or one active variable. -/
theorem forces_product_on (computes : R.CorrectOnRestriction) {j : ℕ}
    (top : j ∈ R.outputProducts) {x : Fin n → Bool} {a b : Token n}
    (left : a ∈ R.tokens (opnd R.circuit j 0)) (right : b ∈ R.tokens (opnd R.circuit j 1))
    (xa : R.meaning x a = true) (xb : R.meaning x b = true) :
    graphFun (residual R.graph R.anchors) ∅ x = true := by
  have has := (R.mem_output _).mp top
  have mul := R.survivor (R.product_instr _ _ has)
  apply (R.output_correct_on computes x).mp
  refine ⟨.product j,has,?_⟩
  change gateVal n R.circuit j (fixInput R.graph R.anchors x) = true
  rw [FoldProg.gate_eq R.circuit R.binary j mul.1]
  have l := (R.correct _ x).mpr ⟨a,left,xa⟩
  have r := (R.correct _ x).mpr ⟨b,right,xb⟩
  simp [mul.2.2,FoldProg.isA,FoldProg.opv,l,r]

theorem forces_product (computes : circuitFun n R.circuit = graphFun R.graph ∅) {j : ℕ}
    (top : j ∈ R.outputProducts) {x : Fin n → Bool} {a b : Token n}
    (left : a ∈ R.tokens (opnd R.circuit j 0)) (right : b ∈ R.tokens (opnd R.circuit j 1))
    (xa : R.meaning x a = true) (xb : R.meaning x b = true) :
    graphFun (residual R.graph R.anchors) ∅ x = true :=
  R.forces_product_on (R.correct_on_of_global computes) top left right xa xb

theorem cross_adj_on (computes : R.CorrectOnRestriction) {j : ℕ}
    (top : j ∈ R.outputProducts) {u v : Fin n}
    (left : u ∈ R.support (opnd R.circuit j 0)) (right : v ∈ R.support (opnd R.circuit j 1)) :
    (residual R.graph R.anchors).Adj u v :=
  (pair_graph _ u v).mp (R.forces_product_on computes top ((R.mem_support _ _).mp left)
    ((R.mem_support _ _).mp right) (by simp [meaning,pairInput]) (by simp [meaning,pairInput]))

theorem cross_adj (computes : circuitFun n R.circuit = graphFun R.graph ∅) {j : ℕ}
    (top : j ∈ R.outputProducts) {u v : Fin n}
    (left : u ∈ R.support (opnd R.circuit j 0)) (right : v ∈ R.support (opnd R.circuit j 1)) :
    (residual R.graph R.anchors).Adj u v :=
  R.cross_adj_on (R.correct_on_of_global computes) top left right

end Restricted
end InnerAndRestriction
