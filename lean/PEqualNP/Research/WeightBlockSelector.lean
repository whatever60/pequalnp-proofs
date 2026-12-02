import PEqualNP.Research.SliceGluingCircuits

/-! # Selecting a weight block with one NOT per binary digit

Once the positive threshold wires for an integer index are present, this
construction computes every equality to that index. The new circuitry uses
linear size in the number of blocks and one shared negation per level.
-/

namespace WeightBlockSelector
open scoped Classical
open Finset MonotoneConstruction PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_lib_1440 (nextWire value withOutput emptyCircuit appendGate appendGates
  appendGates_notCount appendGates_fanInTwo appendGate_wires appendGate_prefix wires_length)

variable {X ι : Type*} {n : ℕ}

structure Added (B D : Circuit) (size inv : ℕ) : Prop where
  pre : B.gates <+: D.gates
  gates : D.size≤B.size+size
  negations : notCount D=notCount B+inv
  basis : FanInTwo B → FanInTwo D

theorem Added.refl (B : Circuit) : Added B B 0 0 := ⟨⟨[],by simp⟩,by simp,by simp,id⟩
theorem Added.trans {A B D : Circuit} {s t h k : ℕ} (l : Added A B s h) (r : Added B D t k) :
    Added A D (s+t) (h+k) :=
  ⟨l.pre.trans r.pre, by have := l.gates; have := r.gates; omega,
    by rw [r.negations,l.negations]; omega,r.basis ∘ l.basis⟩
theorem Added.relax {B D : Circuit} {s t h : ℕ} (a : Added B D s h) (sz : s≤t) :
    Added B D t h := ⟨a.pre,by have := a.gates; omega,a.negations,a.basis⟩

private theorem gate (B : Circuit) (g : Gate)
    (shape : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2) :
    Added B (appendGate B g) 1 (if g.op=.not then 1 else 0) := by
  classical
  refine ⟨appendGate_prefix ..,by simp [appendGate,Circuit.size],?_,?_⟩
  · change notCount (appendGates B [g])=_
    rw [appendGates_notCount]
    by_cases e : g.op=.not <;> simp [e]
  · intro old z hz
    rcases List.mem_append.mp hz with before|new
    · exact old z before
    · exact List.mem_singleton.mp new ▸ shape

private theorem last (input : X → Fin n → Bool) (B : Circuit) (g : Gate) (f : X → Prop)
    (ev : ∀ x, g.op.eval (g.inputs.map (value B (List.ofFn (input x))))=true ↔ f x) :
    Wired input (appendGate B g) f := by
  refine ⟨nextWire n B,by simp [nextWire,appendGate,Circuit.size],fun x => ?_⟩
  have eq : value (appendGate B g) (List.ofFn (input x)) (nextWire n B) =
      g.op.eval (g.inputs.map (value B (List.ofFn (input x)))) := by
    unfold value
    rw [appendGate_wires,List.getD_append_right]
    · simp [wires_length,value]
    · simp [wires_length]
  rw [eq]
  exact ev x

private theorem truth (input : X → Fin n → Bool) (B : Circuit) (b : Bool) :
    ∃ D, Added B D 1 0 ∧ Wired input D (fun _ => b=true) := by
  cases b
  · let g : Gate := ⟨.or,[]⟩
    exact ⟨_,by simpa [g] using gate B g (by simp [g]),last input B g _ (by simp [g,GateOp.eval])⟩
  · let g : Gate := ⟨.and,[]⟩
    exact ⟨_,by simpa [g] using gate B g (by simp [g]),last input B g _ (by simp [g,GateOp.eval])⟩

private theorem both {input : X → Fin n → Bool} {B : Circuit} {f g : X → Prop}
    (w : Wired input B f) (z : Wired input B g) :
    ∃ D, Added B D 1 0 ∧ Wired input D (fun x => f x ∧ g x) := by
  obtain ⟨i,_,wi⟩ := w
  obtain ⟨j,_,wj⟩ := z
  let t : Gate := ⟨.and,[i,j]⟩
  exact ⟨_,by simpa [t] using gate B t (by simp [t]),last input B t _ (by simp [t,GateOp.eval,wi,wj])⟩

private theorem either {input : X → Fin n → Bool} {B : Circuit} {f g : X → Prop}
    (w : Wired input B f) (z : Wired input B g) :
    ∃ D, Added B D 1 0 ∧ Wired input D (fun x => f x ∨ g x) := by
  obtain ⟨i,_,wi⟩ := w
  obtain ⟨j,_,wj⟩ := z
  let t : Gate := ⟨.or,[i,j]⟩
  exact ⟨_,by simpa [t] using gate B t (by simp [t]),last input B t _ (by simp [t,GateOp.eval,wi,wj])⟩

private theorem invert {input : X → Fin n → Bool} {B : Circuit} {f : X → Prop}
    (w : Wired input B f) : ∃ D, Added B D 1 1 ∧ Wired input D (fun x => ¬f x) := by
  obtain ⟨i,_,wi⟩ := w
  let t : Gate := ⟨.not,[i]⟩
  refine ⟨_,by simpa [t] using gate B t (by simp [t]),last input B t _ (fun x => ?_)⟩
  have h := wi x
  cases e : value B (List.ofFn (input x)) i <;> simp_all [t,GateOp.eval]

private theorem together (input : X → Fin n → Bool) (B : Circuit) (I : Finset ι)
    (f : ι → X → Prop) (cost : ℕ)
    (each : ∀ i∈I, ∀ D : Circuit, B.gates <+: D.gates →
      ∃ E, Added D E cost 0 ∧ Wired input E (f i)) :
    ∃ D, Added B D (I.card*cost) 0 ∧ ∀ i∈I, Wired input D (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨B,by simpa using Added.refl B,by simp⟩
  | @insert i I fresh ih =>
    obtain ⟨D,old,ws⟩ := ih (fun j hj => each j (mem_insert_of_mem hj))
    obtain ⟨E,extra,w⟩ := each i (mem_insert_self ..) D old.pre
    refine ⟨E,(old.trans extra).relax (by simp [fresh,Nat.add_mul]),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact w
    · exact (ws _ h).keep extra.pre

private theorem disjoin (input : X → Fin n → Bool) (B : Circuit) (I : Finset ι)
    (f : ι → X → Prop) (ws : ∀ i∈I, Wired input B (f i)) :
    ∃ E, Added B E (I.card+1) 0 ∧ Wired input E (fun x => ∃ i∈I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨D,a,w⟩ := truth input B false
    exact ⟨D,by simpa using a,w.congr (by simp)⟩
  | @insert i I fresh ih =>
    obtain ⟨D,a,w⟩ := ih (fun j h => ws j (mem_insert_of_mem h))
    obtain ⟨E,b,w'⟩ := either ((ws i (mem_insert_self ..)).keep a.pre) w
    exact ⟨E,(a.trans b).relax (by simp [fresh]),w'.congr (by simp)⟩

/-- The given threshold wires may be shared across all recursion levels. -/
theorem decode (h : ℕ) (input : X → Fin n → Bool) (B : Circuit) (z : X → ℕ)
    (bound : ∀ x, z x<2^h) (thresholds : ∀ j<2^h, Wired input B (fun x => j≤z x)) :
    ∃ E, Added B E (8*2^h-7) h ∧ ∀ j<2^h, Wired input E (fun x => z x=j) := by
  classical
  induction h generalizing B z with
  | zero =>
    obtain ⟨D,a,w⟩ := truth input B true
    exact ⟨D,by simpa using a,fun j hj => w.congr (fun x => by have := bound x; simp_all)⟩
  | succ h ih =>
    let K := 2^h
    have pow : 2^(h+1)=2*K := by simp [K,pow_succ,Nat.mul_comm]
    have hi (x : X) : z x<2*K := pow ▸ bound x
    obtain ⟨D,prev,ws⟩ := ih B (fun x => z x/2) (fun x => by have := hi x; omega)
      (fun j hj => (thresholds (2*j) (by rw [pow]; change j<K at hj; omega)).congr (fun x => by omega))
    let term (j : ℕ) (x : X) := z x/2=j ∧ 2*j+1≤z x
    obtain ⟨F,terms,tw⟩ := together input D (range K) term 1 (by
      intro j hj T pre
      have jK := mem_range.mp hj
      exact both ((ws j jK).keep pre)
        ((thresholds (2*j+1) (by rw [pow]; omega)).keep (prev.pre.trans pre)))
    obtain ⟨G,ors,odd⟩ := disjoin input F (range K) term tw
    have ow := odd.congr (g := fun x => z x%2=1) (fun x => by
      constructor
      · rintro ⟨j,_,eq,lo⟩; omega
      · intro e
        exact ⟨z x/2,mem_range.mpr (by have := hi x; omega),rfl,by omega⟩)
    obtain ⟨H,one,even⟩ := invert ow
    have grow := ((terms.trans ors).trans one)
    obtain ⟨E,children,out⟩ := together input H (range (2*K)) (fun j x => z x=j) 1 (by
      intro j hj T pre
      have lo : j<2*K := mem_range.mp hj
      have parent := (ws (j/2) (by change j/2<K; omega)).keep (grow.pre.trans pre)
      by_cases b : j%2=1
      · obtain ⟨A,a,w⟩ := both parent ((ow.keep one.pre).keep pre)
        exact ⟨A,a,w.congr (fun x => by omega)⟩
      · obtain ⟨A,a,w⟩ := both parent (even.keep pre)
        exact ⟨A,a,w.congr (fun x => by omega)⟩)
    have all := (prev.trans grow).trans children
    refine ⟨E,all.relax ?_,fun j hj => out j (mem_range.mpr (pow ▸ hj))⟩
    have pos : 0<K := pow_pos (by decide) _
    simp only [card_range,mul_one,pow]
    change 8*K-7+(K+(K+1)+1)+2*K ≤ 8*(2*K)-7
    omega

private theorem bank (input : X → Fin n → Bool) (B : Circuit) (zero : Wired input B (fun _ => False))
    (K s : ℕ) (circs : Fin K → Circuit) (mono : ∀ i, Monotone2 (circs i))
    (size : ∀ i, (circs i).size≤ s) :
    ∃ D, Ext B D (K*s) ∧ ∀ i, Wired input D (fun x => (circs i).eval (List.ofFn (input x))=true) := by
  obtain ⟨D,ex,w⟩ := batch input B (univ : Finset (Fin K))
    (fun i x => (circs i).eval (List.ofFn (input x))=true) s (by
      intro i _ T pre
      obtain ⟨D,e,z⟩ := CircuitSubstitution.copy input T (circs i) input Fin.val (mono i)
        (fun j => by dsimp [nextWire]; omega) (by
          intro x j
          rw [PEqualNP.Outside.L_lib_1440.value_input T _ (by simp : j.val<(List.ofFn (input x)).length)]
          simp [List.getD_eq_getElem]) (zero.keep pre)
      exact ⟨D,e.relax (size i),z⟩)
  exact ⟨D,by simpa using ex,fun i => w i (mem_univ _)⟩

private theorem mono_fan {B : Circuit} (m : Monotone2 B) : FanInTwo B := by
  intro g hg
  obtain ⟨op,arity⟩ := m g hg
  refine ⟨?_,arity⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
  tauto

private theorem mono_count {B : Circuit} (m : Monotone2 B) : notCount B=0 := by
  unfold notCount
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro g hg
  have op := (m g hg).1
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op
  rcases op with op|op <;> simp [op]

/-- Block answers only need to agree on the part of the domain where that
block is selected. Both the gate bound and the NOT count use the desk model. -/
theorem select_blocks (input : X → Fin n → Bool) (z : X → ℕ) (f : X → Prop) (h s t : ℕ)
    (bound : ∀ x, z x<2^h)
    (thresholds : ∀ i : Fin (2^h), ∃ C : Circuit, Monotone2 C ∧ C.size≤t ∧
      ∀ x, C.eval (List.ofFn (input x))=true ↔ i.val≤z x)
    (blocks : ∀ i : Fin (2^h), ∃ C : Circuit, Monotone2 C ∧ C.size≤ s ∧
      ∀ x, z x=i.val → (C.eval (List.ofFn (input x))=true ↔ f x)) :
    ∃ C : Circuit, FanInTwo C ∧ notCount C=h ∧ C.size≤2^h*(s+t+10)+2 ∧
      ∀ x, C.eval (List.ofFn (input x))=true ↔ f x := by
  classical
  let K := 2^h
  choose thr tm ts okT using thresholds
  choose blk bm bs okB using blocks
  obtain ⟨A,init,c⟩ := const_wire input emptyCircuit false
  have zero := c.congr (g := fun _ => False) (by simp)
  obtain ⟨B,th,tw⟩ := bank input A zero K t thr tm ts
  obtain ⟨D,bl,bw⟩ := bank input B (zero.keep th.pre) K s blk bm bs
  obtain ⟨E,dec,eq⟩ := decode h input D z bound (fun j hj =>
    ((tw ⟨j,hj⟩).keep bl.pre).congr (fun x => okT _ x))
  let term (j : Fin K) (x : X) := z x=j.val ∧ (blk j).eval (List.ofFn (input x))=true
  obtain ⟨G,pairs,terms⟩ := together input E (univ : Finset (Fin K)) term 1 (by
    intro j _ T pre
    exact both ((eq j.val j.isLt).keep pre) ((bw j).keep (dec.pre.trans pre)))
  obtain ⟨R,output,answer⟩ := disjoin input G (univ : Finset (Fin K)) term terms
  have positive := (init.trans th).trans bl
  have mon := positive.legal (by simp [emptyCircuit,Monotone2])
  have mixed := (dec.trans pairs).trans output
  obtain ⟨i,_,wi⟩ := answer
  refine ⟨withOutput R i,mixed.basis (mono_fan mon),?_,?_,fun x => ?_⟩
  · change notCount R=h
    rw [mixed.negations,mono_count mon]
    simp
  · change R.size≤_
    have a := positive.size
    have b := mixed.gates
    have emp : emptyCircuit.size=0 := rfl
    rw [emp] at a
    simp only [card_univ,Fintype.card_fin,mul_one] at b
    change R.size≤K*(s+t+10)+2
    change R.size≤D.size+(8*K-7+K+(K+1)) at b
    rw [Nat.mul_add,Nat.mul_add]
    omega
  · change value R (List.ofFn (input x)) i=true ↔ _
    rw [wi]
    constructor
    · rintro ⟨j,_,e,hit⟩
      exact (okB j x e).mp hit
    · intro fx
      let j : Fin K := ⟨z x,bound x⟩
      exact ⟨j,mem_univ _,rfl,(okB j x rfl).mpr fx⟩

open SliceGluing SliceGluingCircuits

private theorem count_gate (n p : ℕ) :
    ∃ C : Circuit, Monotone2 C ∧ C.size≤2+n*(2*n) ∧
      ∀ x : Finset (Fin n), C.eval (List.ofFn (bits x))=true ↔ p≤x.card := by
  classical
  have none : Monotone2 emptyCircuit := by simp [emptyCircuit,Monotone2]
  have emp : emptyCircuit.size=0 := rfl
  by_cases le : p≤n
  · obtain ⟨D,e,w⟩ := threshold (@bits n) emptyCircuit (univ : Finset (Fin n))
      (fun i x => bits x i=true) n (fun i _ => input_wire bits emptyCircuit i)
    obtain ⟨i,_,ev⟩ := w p le
    refine ⟨withOutput D i,e.legal none,by simpa [withOutput,Circuit.size,emptyCircuit] using e.size,fun x => ?_⟩
    change value D _ i=true ↔ _
    rw [ev x]
    simp [positives,bits]
  · obtain ⟨D,e,w⟩ := const_wire (@bits n) emptyCircuit false
    obtain ⟨i,_,ev⟩ := w
    refine ⟨withOutput D i,e.legal none,?_,fun x => ?_⟩
    · change D.size≤_
      have sz := e.size
      rw [emp] at sz
      omega
    · change value D _ i=true ↔ _
      rw [ev x]
      have small : x.card≤n := by simpa using card_le_univ x
      simp; omega

/-- Width w can be covered by 2^h blocks of at most d weights each.
The individual full extended slices supply all the positive block circuits. -/
theorem glue_width {n a w s h d : ℕ} (f : Predicate n) (mono : Monotone f)
    (inRange : a+w≤n) (dpos : 0<d) (covers : w<2^h*d)
    (slices : ∀ r, a≤r → r≤a+w →
      ∃ C : Circuit, Monotone2 C ∧ C.size≤ s ∧ Realizes C (band f r r)) :
    ∃ C : Circuit, FanInTwo C ∧ notCount C=h ∧
      C.size≤2^h*((n+1)^(d-1)*(s+2*n^2+6)+(2+n*(2*n))+10)+2 ∧
      ∀ x : Finset (Fin n), a≤x.card → x.card≤a+w →
        (C.eval (List.ofFn (bits x))=true ↔ f x) := by
  classical
  let X := {x : Finset (Fin n) // a≤x.card ∧ x.card≤a+w}
  let input (x : X) := bits x.val
  let index (x : X) := (x.val.card-a)/d
  have bound (x : X) : index x<2^h := by
    apply (Nat.div_lt_iff_lt_mul dpos).mpr
    have := x.property
    omega
  have cuts (i : Fin (2^h)) := count_gate n (a+i.val*d)
  obtain ⟨C,basis,inv,size,ev⟩ := select_blocks input index (fun x => f x.val) h
      ((n+1)^(d-1)*(s+2*n^2+6)) (2+n*(2*n)) bound (by
        intro i
        obtain ⟨C,basis,cost,ok⟩ := cuts i
        refine ⟨C,basis,cost,fun x => (ok x.val).trans ?_⟩
        change a+i.val*d≤x.val.card ↔ i.val≤(x.val.card-a)/d
        rw [Nat.le_div_iff_mul_le dpos]
        have := x.property; omega) (by
        intro i
        let b := i.val*d
        let step := min (d-1) (w-b)
        by_cases valid : b≤w
        · have fits : a+b+step≤a+w := by dsimp [step]; omega
          obtain ⟨D,legal,small,res⟩ := fixed_width_bound (a := a+b) (w := step) f mono
            (fits.trans inRange) (fun j lo hi => slices j (by omega) (by omega))
          refine ⟨D,legal,small.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
            (show step≤d-1 from min_le_left ..))),fun x hit => ?_⟩
          have eq : (x.val.card-a)/d=i.val := hit
          have lo := Nat.div_mul_le_self (x.val.card-a) d
          have hi := Nat.mod_lt (x.val.card-a) dpos
          have split := Nat.mod_add_div (x.val.card-a) d
          rw [eq] at lo split
          rw [Nat.mul_comm d i.val] at split
          have xr := x.property
          have inside : a+b≤x.val.card ∧ x.val.card≤a+b+step := by dsimp [b,step]; omega
          exact (res x.val).trans (by simp [band,inside.1,not_lt_of_ge inside.2])
        · obtain ⟨D,leg,small,res⟩ := slices a (le_refl _) (by omega)
          refine ⟨D,leg,small.trans ?_,fun x hit => ?_⟩
          · have pw : 1≤(n+1)^(d-1) := Nat.one_le_pow _ _ (by omega)
            nlinarith
          · have lo := Nat.div_mul_le_self (x.val.card-a) d
            change (x.val.card-a)/d=i.val at hit
            rw [hit] at lo
            have xr := x.property
            dsimp [b] at valid
            omega)
  exact ⟨C,basis,inv,size,fun x lo hi => ev ⟨x,lo,hi⟩⟩

end WeightBlockSelector
