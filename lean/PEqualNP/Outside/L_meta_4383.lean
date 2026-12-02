import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_4383

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

-- The wire-level substitution lemma follows the checked proof of L-meta-3453.
def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma wire_relation {n : ℕ} {C : Circuit} {u : ℕ} {sigma : ℕ → ℕ} {x : Fin n → Bool}
    (R : Bool → Bool → Prop) (reflR : ∀ b, R b b)
    (transR : ∀ {a b c}, R a b → R b c → R a c) (mono : OpMono R)
    (hC : PEqualNP.TopForm.IsAO2 n C) (hs : ∀ r, sigma r < n + u)
    (reads : ∀ r < C.gates.length, n + u ∈ (gateAt C r).inputs →
      R (val C (List.ofFn x) (sigma r)) (val C (List.ofFn x) (n + u))) :
    ∀ i, R (val (PEqualNP.FactorSubst.substReads C n u sigma) (List.ofFn x) i)
      (val C (List.ofFn x) i) := by
  let D := PEqualNP.FactorSubst.substReads C n u sigma
  let z := List.ofFn x
  have hz : z.length = n := by simp [z]
  have len : D.gates.length = C.gates.length := by simp [D, PEqualNP.FactorSubst.substReads]
  change ∀ i, R (val D z i) (val C z i)
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hin : i < n
    · rw [val_input hz hin, val_input hz hin]
      exact reflR _
    by_cases hout : n + C.gates.length ≤ i
    · rw [val_ge hz (show n + D.gates.length ≤ i by omega), val_ge hz hout]
      exact reflR _
    let r := i - n
    have hi : i = n + r := by dsimp [r]; omega
    have hr : r < C.gates.length := by omega
    have hd : r < D.gates.length := by omega
    let sub := fun j : ℕ => if j = n + u then sigma r else j
    have atD : gateAt D r = ⟨(gateAt C r).op, (gateAt C r).inputs.map sub⟩ := by
      rw [gateAt_eq hd, gateAt_eq hr]
      simp [D, PEqualNP.FactorSubst.substReads, sub]
    rw [hi, val_gate hz hd, val_gate hz hr, atD, List.map_map]
    apply mono _ (hC.1 _ (gateAt_mem hr))
    intro j hj
    have hjlt := hC.2.1 r hr j hj
    have hsig := hs r
    have hsub : sub j < n + r := by
      dsimp [sub]
      split <;> omega
    simp only [Function.comp_apply, ite_eq_left hsub, ite_eq_left hjlt]
    by_cases he : j = n + u
    · subst j
      simpa only [sub, ite_eq_left rfl] using transR (ih (sigma r) (by omega)) (reads r hr hj)
    · simpa [sub, he] using ih j (by omega)


open PEqualNP MetaComplexity TopForm

abbrev onWire {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) := val C (List.ofFn x) w

lemma input_at {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : Fin n) : onWire C x i.val=x i := by
  unfold onWire
  rw [val_input (by simp : (List.ofFn x).length=n) i.isLt]
  simp [List.getD_eq_getElem?_getD,i.isLt]

lemma monotone_wire {n : ℕ} (C : Circuit) (positive : ∀ g∈C.gates, g.op=GateOp.and ∨ g.op=GateOp.or)
    (x y : Fin n → Bool) (subset : ∀ i, x i=true → y i=true) (w : ℕ) : onWire C x w=true → onWire C y w=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases low : w < n
    · exact (input_at C x ⟨w,low⟩).symm ▸ ((input_at C y ⟨w,low⟩).symm ▸ subset ⟨w,low⟩)
    unfold onWire
    by_cases big : n+C.gates.length≤w
    · rw [val_ge (by simp : (List.ofFn x).length=n) big]; simp
    let j := w-n
    have eq : w=n+j := by dsimp [j]; omega
    have hj : j<C.gates.length := by omega
    rw [eq,val_gate (by simp : (List.ofFn x).length=n) hj,val_gate (by simp : (List.ofFn y).length=n) hj]
    apply opMono_imp _ (positive _ (gateAt_mem hj))
    intro u _
    by_cases earlier : u<n+j
    · simpa only [ite_eq_left earlier] using ih u (by omega)
    · simp [earlier]

lemma subst_positive {n : ℕ} (C : Circuit) (j : ℕ) (s : ℕ → ℕ) (ao : IsAO2 n C) :
    ∀ g∈(FactorSubst.substReads C n j s).gates, g.op=GateOp.and ∨ g.op=GateOp.or := by
  intro g hg
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hg
  have bound : k<C.gates.length := by simpa [FactorSubst.substReads] using hk
  simpa [FactorSubst.substReads] using ao.1 C.gates[k] (List.getElem_mem bound)

/-- A family of true input vectors generating all true inputs is enough for checking
completeness of a downward substitution. Different readers may use different aliases. -/
lemma preserve_generators {n : ℕ} (C : Circuit) (j : ℕ) (s : ℕ → ℕ) (ao : IsAO2 n C)
    (early : ∀ r, s r<n+j) (basis : (Fin n → Bool) → Prop)
    (gen : ∀ x, circuitFun n C x=true → ∃ z, basis z ∧ circuitFun n C z=true ∧ ∀ i, z i=true → x i=true)
    (below : ∀ (x : Fin n → Bool) r, onWire C x (s r)=true → onWire C x (n+j)=true)
    (equal : ∀ z, basis z → ∀ r, onWire C z (s r)=onWire C z (n+j)) :
    ∀ x, circuitFun n (FactorSubst.substReads C n j s) x=circuitFun n C x := by
  intro x
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact wire_relation (fun a b => a=true → b=true) (fun _ h => h) (fun f g h => g (f h))
      opMono_imp ao early (fun r _ _ => below x r) C.output
  · intro yes
    obtain ⟨z,hz,on,sub⟩ := gen x yes
    have same := wire_relation Eq (fun _ => rfl) (fun a b => a.trans b) opMono_eq ao early
      (fun r _ _ => equal z hz r) C.output
    exact monotone_wire _ (subst_positive C j s ao) z x sub C.output (same.trans on)

abbrev pair {n : ℕ} (a b : Fin n) (i : Fin n) := decide (i=a ∨ i=b)

lemma pair_sub {n : ℕ} {a b : Fin n} {x : Fin n → Bool} (ha : x a=true) (hb : x b=true) :
    ∀ i, pair a b i=true → x i=true := by
  intro i hi
  rcases of_decide_eq_true hi with e | e
  · exact e ▸ ha
  · exact e ▸ hb

abbrev graphValue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) :=
  decide (∃ a b, G.Adj a b ∧ x a=true ∧ x b=true)

/-- Replace any gate by its edge-supported part when an earlier wire already computes it. -/
lemma edge_replacement {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j y : ℕ)
    (ao : IsAO2 n C) (truth : ∀ x, circuitFun n C x=graphValue G x) (early : y<n+j)
    (replacement : ∀ (x : Fin n → Bool), onWire C x y=decide (∃ a b, G.Adj a b ∧ x a=true ∧ x b=true ∧ onWire C (pair a b) (n+j)=true)) :
    ∀ x, circuitFun n (FactorSubst.substReads C n j (fun _ => y)) x=graphValue G x := by
  let B (z : Fin n → Bool) := ∃ a b, G.Adj a b ∧ z=pair a b
  have gen (x : Fin n → Bool) (hit : circuitFun n C x=true) :
      ∃ z, B z ∧ circuitFun n C z=true ∧ ∀ i, z i=true → x i=true := by
    obtain ⟨a,b,e,ha,hb⟩ := of_decide_eq_true ((truth x).symm.trans hit)
    exact ⟨pair a b,⟨a,b,e,rfl⟩,(truth _).trans (decide_eq_true ⟨a,b,e,by simp [pair],by simp [pair]⟩),pair_sub ha hb⟩
  have below (x : Fin n → Bool) (_r : ℕ) (h : onWire C x y=true) : onWire C x (n+j)=true := by
    obtain ⟨a,b,_,ha,hb,old⟩ := of_decide_eq_true ((replacement x).symm.trans h)
    exact monotone_wire C ao.1 _ x (pair_sub ha hb) _ old
  have eqv (z : Fin n → Bool) (hz : B z) (r : ℕ) : onWire C z y=onWire C z (n+j) := by
    obtain ⟨a,b,e,rfl⟩ := hz
    apply Bool.eq_iff_iff.mpr
    exact ⟨below _ r,fun old => (replacement _).trans (decide_eq_true ⟨a,b,e,by simp [pair],by simp [pair],old⟩)⟩
  intro x
  exact (preserve_generators C j (fun _ => y) ao (fun _ => early) B gen below eqv x).trans (truth x)


lemma star_replacement {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit) (j w y : ℕ) (v : Fin n)
    (ao : IsAO2 n C) (hj : j<C.gates.length) (mul : (gateAt C j).op=GateOp.and)
    (children : (gateAt C j).inputs=[w,v.val] ∨ (gateAt C j).inputs=[v.val,w])
    (truth : ∀ x, circuitFun n C x=graphValue G x) (early : y<n+j)
    (replacement : ∀ x : Fin n → Bool, onWire C x y=(x v && decide (∃ u : Fin n,
      G.Adj u v ∧ x u=true ∧ onWire C (pair u v) w=true))) :
    ∀ x, circuitFun n (FactorSubst.substReads C n j (fun _ => y)) x=graphValue G x := by
  have back : w<n+j := ao.2.1 j hj w (by rcases children with a|a <;> simp [a])
  have vback : v.val<n+j := by omega
  have value (z : Fin n → Bool) : onWire C z (n+j)=(onWire C z w && z v) := by
    change val C (List.ofFn z) (n+j)=_
    rw [val_gate (by simp : (List.ofFn z).length=n) hj,mul]
    have vv : val C (List.ofFn z) v.val=z v := input_at C z v
    rcases children with a | a
    · simp [a,GateOp.eval,back,vback,vv,onWire]
    · simp [a,GateOp.eval,back,vback,vv,onWire,Bool.and_comm]
  apply edge_replacement G C j y ao truth early
  intro x
  rw [replacement]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨vv,u,h,uu,hit⟩
    exact ⟨u,v,h,uu,vv,by rw [value,hit]; simp [pair]⟩
  · rintro ⟨a,b,h,aa,bb,hit⟩
    rw [value,Bool.and_eq_true_iff] at hit
    rcases of_decide_eq_true hit.2 with eq | eq
    · subst v
      have comm : pair b a=pair a b := by funext i; simp [pair,or_comm]
      exact ⟨aa,b,h.symm,bb,comm ▸ hit.1⟩
    · subst v
      exact ⟨bb,a,h,aa,hit.1⟩

end PEqualNP.Outside.L_meta_4383

open PEqualNP.Outside.L_meta_4383

theorem PEqualNP.Outside.L_meta_4383 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : PEqualNP.CircuitLowerBounds.Circuit) (j w y : ℕ) (v : Fin n),
  PEqualNP.TopForm.IsAO2 n C → j < C.gates.length →
  (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = PEqualNP.CircuitLowerBounds.GateOp.and →
  ((PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs = [w, ↑v] ∨
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs = [↑v, w]) →
  (∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n C x =
      decide (∃ a b : Fin n, G.Adj a b ∧ x a = true ∧ x b = true)) →
  y < n + j →
  (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD y false =
      (x v && decide (∃ u : Fin n, G.Adj u v ∧ x u = true ∧
        (C.wires (List.ofFn (fun i => decide (i = u ∨ i = v)))).getD w false = true))) →
  ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.circuitFun n (PEqualNP.FactorSubst.substReads C n j (fun _ => y)) x =
      decide (∃ a b : Fin n, G.Adj a b ∧ x a = true ∧ x b = true) := by
  intro n G _ C j w y v ao hj mul children truth early replacement
  exact star_replacement G C j w y v ao hj mul children truth early replacement
