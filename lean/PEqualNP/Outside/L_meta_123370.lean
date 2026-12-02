import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123370

abbrev E (n : Nat) := n * (n-1) / 2

theorem E_mono {a b : Nat} (h : a ≤ b) : E a ≤ E b := by
  simpa only [Nat.choose_two_right] using Nat.choose_le_choose 2 h

theorem E_succ (n : Nat) : E (n+1) = E n + n := by
  rw [show E (n+1) = (n+1).choose 2 from (Nat.choose_two_right _).symm,
    show E n = n.choose 2 from (Nat.choose_two_right _).symm, Nat.choose_succ_succ]
  simp [Nat.add_comm]

theorem code_lt {i j n : Nat} (hi : i < j) (hj : j < n) : E j+i < E n := by
  have h := E_mono (a := j+1) (b := n) (by omega)
  rw [E_succ] at h
  omega

theorem code_unique {i j u v : Nat} (hi : i < j) (hu : u < v) (eq : E j+i = E v+u) :
    i = u ∧ j = v := by
  rcases lt_trichotomy j v with h | h | h
  · have := code_lt hi h
    omega
  · subst v
    exact ⟨by omega, rfl⟩
  · have := code_lt hu h
    omega

abbrev V (m p : Nat) := m+2*p
abbrev matchingIndex (m h : Nat) := E (m+2*h+1) + (m+2*h)

def oldVertex (m p : Nat) : Fin m ↪ Fin (V m p) := Fin.castLEEmb (by dsimp [V]; omega)
def oldEdge (m p : Nat) : Fin (E m) ↪ Fin (E (V m p)) :=
  Fin.castLEEmb (E_mono (by dsimp [V]; omega))

theorem matching_lt (m p : Nat) (h : Fin p) : matchingIndex m h < E (V m p) :=
  code_lt (by omega) (by have := h.isLt; dsimp [V]; omega)

theorem matching_ge (m h : Nat) : E m ≤ matchingIndex m h := by
  have := E_mono (a := m) (b := m+2*h+1) (by omega)
  dsimp [matchingIndex]
  omega

def freshEdge (m p : Nat) : Fin p ↪ Fin (E (V m p)) where
  toFun h := ⟨matchingIndex m h, matching_lt m p h⟩
  inj' := by
    intro h h' eq
    have eq' : matchingIndex m h.val = matchingIndex m h'.val := congrArg Fin.val eq
    have := (code_unique (Nat.lt_succ_self _) (Nat.lt_succ_self _) eq').1
    apply Fin.ext
    omega

def pad {m p : Nat} (x : Fin (E m) → Bool) (z : Fin (E (V m p))) : Bool :=
  if hz : z.val < E m then x ⟨z.val, hz⟩ else
    decide (∃ h : Fin p, z.val = matchingIndex m h.val)

def on {n : Nat} (x : Fin n → Bool) := Finset.univ.filter fun z => x z = true

theorem wt_on {n : Nat} (x : Fin n → Bool) : (List.ofFn x).count true = (on x).card := by
  induction n with
  | zero => simp [on]
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, on, Fin.card_filter_univ_succ]
    rw [ih]
    cases h : x 0 <;> simp [on, Nat.add_comm]

theorem on_pad {m p : Nat} (x : Fin (E m) → Bool) :
    on (pad (p := p) x) = (on x).map (oldEdge m p) ∪ Finset.univ.map (freshEdge m p) := by
  ext z
  simp only [on, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_map]
  by_cases h : z.val < E m
  · simp only [pad, dite_eq_left h]
    constructor
    · intro yes
      exact Or.inl ⟨⟨z.val,h⟩, yes, Fin.ext rfl⟩
    · rintro (⟨i, yes, rfl⟩ | ⟨i, hi⟩)
      · exact yes
      · have eq : matchingIndex m i.val = z.val := congrArg Fin.val hi
        have := matching_ge m i.val
        omega
  · simp only [pad, dite_eq_right h, decide_eq_true_eq]
    constructor
    · rintro ⟨i, eq⟩
      exact Or.inr ⟨i, Fin.ext eq.symm⟩
    · rintro (⟨i, _, hi⟩ | ⟨i, hi⟩)
      · have eq : i.val = z.val := congrArg Fin.val hi
        have := i.isLt
        omega
      · exact ⟨i, (congrArg Fin.val hi).symm⟩

theorem pad_wt {m p : Nat} (x : Fin (E m) → Bool) :
    (List.ofFn (pad (p := p) x)).count true = p + (List.ofFn x).count true := by
  have disj : Disjoint ((on x).map (oldEdge m p)) (Finset.univ.map (freshEdge m p)) := by
    rw [Finset.disjoint_left]
    intro z ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hb
    have eq : matchingIndex m j.val = i.val := congrArg Fin.val hj
    have := matching_ge m j.val
    have := i.isLt
    omega
  rw [wt_on, wt_on, on_pad, Finset.card_union_of_disjoint disj]
  simp [add_comm]

def Clique {n : Nat} (k : Nat) (x : Fin (E n) → Bool) : Prop :=
  ∃ K : Finset (Fin n), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
    (List.ofFn x).getD (E j.val + i.val) false = true

theorem read_ofFn {n z : Nat} (x : Fin n → Bool) (h : z < n) :
    (List.ofFn x).getD z false = x ⟨z,h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_ofFn]

theorem read_old {m p : Nat} (x : Fin (E m) → Bool) {i j : Nat} (hi : i < j) (hj : j < m) :
    (List.ofFn (pad (p := p) x)).getD (E j+i) false = (List.ofFn x).getD (E j+i) false := by
  have h := code_lt hi hj
  have h' : E j+i < E (V m p) := h.trans_le (E_mono (by dsimp [V]; omega))
  rw [read_ofFn _ h', read_ofFn _ h]
  simp [pad, h]

theorem read_fresh {m p : Nat} (x : Fin (E m) → Bool) {i j : Fin (V m p)}
    (hi : i.val < j.val) (hj : m ≤ j.val) :
    (List.ofFn (pad (p := p) x)).getD (E j.val+i.val) false = true →
      ∃ h : Fin p, i.val = m+2*h.val ∧ j.val = m+2*h.val+1 := by
  have small := code_lt hi j.isLt
  rw [read_ofFn _ small]
  have limit : ¬ E j.val + i.val < E m := by have := E_mono hj; omega
  simp only [pad, dite_eq_right limit, decide_eq_true_eq]
  rintro ⟨h, eq⟩
  exact ⟨h, code_unique hi (Nat.lt_succ_self _) eq⟩

theorem original_vertices {m p k : Nat} (x : Fin (E m) → Bool) (hk : 3 ≤ k)
    {K : Finset (Fin (V m p))} (card : K.card = k)
    (adj : ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
      (List.ofFn (pad (p := p) x)).getD (E j.val + i.val) false = true) :
    ∀ i ∈ K, i.val < m := by
  intro i hi
  by_contra large
  have neigh (y : Fin (V m p)) (hy : y ∈ K.erase i) :
      ∃ h : Fin p, (i.val = m+2*h.val ∧ y.val = m+2*h.val+1) ∨
        (y.val = m+2*h.val ∧ i.val = m+2*h.val+1) := by
    obtain ⟨different, mem⟩ := Finset.mem_erase.mp hy
    have d : y.val ≠ i.val := fun h => different (Fin.ext h)
    rcases lt_or_gt_of_ne d with h | h
    · obtain ⟨w, hw⟩ := read_fresh x h (by omega) (adj y mem i hi h)
      exact ⟨w, Or.inr hw⟩
    · obtain ⟨w, hw⟩ := read_fresh x h (by omega) (adj i hi y mem h)
      exact ⟨w, Or.inl hw⟩
  have two : 1 < (K.erase i).card := by have := Finset.card_erase_add_one hi; omega
  obtain ⟨u, hu, w, hw, different⟩ := Finset.one_lt_card.mp two
  obtain ⟨q, hq⟩ := neigh u hu
  obtain ⟨q', hq'⟩ := neigh w hw
  apply different
  apply Fin.ext
  rcases hq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hq' with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;> omega

theorem clique_pad {m p k : Nat} (hk : 3 ≤ k) (x : Fin (E m) → Bool) :
    Clique k (pad (p := p) x) ↔ Clique k x := by
  constructor
  · rintro ⟨K, card, adj⟩
    have inside := original_vertices x hk card adj
    let L := Finset.univ.filter fun i : Fin m => oldVertex m p i ∈ K
    have cast_eq : L.map (oldVertex m p) = K := by
      ext i
      constructor
      · intro h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hz).2
      · intro h
        let z : Fin m := ⟨i.val, inside i h⟩
        have eq : oldVertex m p z = i := Fin.ext rfl
        exact Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ h⟩, eq⟩
    refine ⟨L, ?_, ?_⟩
    · simpa [← cast_eq] using card
    · intro i hi j hj lt
      have h := adj (oldVertex m p i) (Finset.mem_filter.mp hi).2
        (oldVertex m p j) (Finset.mem_filter.mp hj).2 lt
      exact (read_old (p := p) x lt j.isLt) ▸ h
  · rintro ⟨L, card, adj⟩
    refine ⟨L.map (oldVertex m p), by simpa using card, ?_⟩
    intro i hi j hj lt
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hj
    exact (read_old (p := p) x lt w.isLt).trans (adj u hu w hw lt)


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Source := Bool ⊕ Nat

def readSource (w : List Bool) : Source → Bool
  | .inl b => b
  | .inr i => w.getD i false

def variableOf : Source → Option Nat
  | .inl _ => none
  | .inr i => some i

def constantGate (b : Bool) : Gate := if b then ⟨.and, []⟩ else ⟨.or, []⟩

def compileGate (mapWire : Nat → Source) (g : Gate) : Gate :=
  let wires := g.inputs.map mapWire
  match g.op with
  | .and => if Sum.inl false ∈ wires then constantGate false else ⟨.and, wires.filterMap variableOf⟩
  | _ => if Sum.inl true ∈ wires then constantGate true else ⟨.or, wires.filterMap variableOf⟩

def runGate (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem read_and (w : List Bool) (l : List Source) :
    (l.map (readSource w)).all id =
      if Sum.inl false ∈ l then false else ((l.filterMap variableOf).map fun i => w.getD i false).all id := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a with
    | inl b => cases b <;> simp [readSource, variableOf, ih]
    | inr i =>
      by_cases h : Sum.inl false ∈ t <;> simp [readSource, variableOf, ih, h]

theorem read_or (w : List Bool) (l : List Source) :
    (l.map (readSource w)).any id =
      if Sum.inl true ∈ l then true else ((l.filterMap variableOf).map fun i => w.getD i false).any id := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a with
    | inl b => cases b <;> simp [readSource, variableOf, ih]
    | inr i =>
      by_cases h : Sum.inl true ∈ t <;> simp [readSource, variableOf, ih, h]

theorem compileGate_run (f : Nat → Source) (g : Gate) (old new : List Bool)
    (ok : g.op = .and ∨ g.op = .or)
    (wires : ∀ i, old.getD i false = readSource new (f i)) :
    runGate new (compileGate f g) = runGate old g := by
  have eq : g.inputs.map (fun i => old.getD i false) = (g.inputs.map f).map (readSource new) := by
    simp only [List.map_map]
    exact List.map_congr_left (fun i _ => wires i)
  unfold runGate
  rw [eq]
  rcases ok with ha | ho
  · rw [ha]
    change _ = ((g.inputs.map f).map (readSource new)).all id
    rw [read_and]
    by_cases h : Sum.inl false ∈ g.inputs.map f <;>
      simp only [compileGate, ha, h, ite_true, ite_false, constantGate, GateOp.eval]; rfl
  · rw [ho]
    change _ = ((g.inputs.map f).map (readSource new)).any id
    rw [read_or]
    by_cases h : Sum.inl true ∈ g.inputs.map f <;>
      simp only [compileGate, ho, h, ite_true, ite_false, constantGate, GateOp.eval]; rfl

theorem compileGate_ok (f : Nat → Source) (g : Gate) (len : g.inputs.length ≤ 2) :
    (compileGate f g).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ (compileGate f g).inputs.length ≤ 2 := by
  have small : ((g.inputs.map f).filterMap variableOf).length ≤ 2 :=
    (List.length_filterMap_le _ _).trans (by simpa using len)
  cases h : g.op <;> simp only [compileGate, h] <;> split <;> simp [constantGate, -List.filterMap_map, small]

def remap (m p q : Nat) : Source :=
  if q < E m then .inr q else if q < E (V m p) then .inl (decide (∃ h : Fin p, q = matchingIndex m h.val))
  else .inr (E m + (q - E (V m p)))

theorem remap_read {m p : Nat} (x : Fin (E m) → Bool) (tail : List Bool) (q : Nat) :
    ((List.ofFn (pad (p := p) x)) ++ tail).getD q false =
    readSource ((List.ofFn x) ++ tail) (remap m p q) := by
  have hm : E m ≤ E (V m p) := E_mono (by dsimp [V]; omega)
  by_cases old : q < E m
  · have high : q < E (V m p) := by omega
    rw [List.getD_append _ _ _ _ (by simpa), read_ofFn _ high]
    simp only [remap, ite_eq_left old, readSource, pad, dite_eq_left old]
    rw [List.getD_append _ _ _ _ (by simpa), read_ofFn _ old]
  · by_cases high : q < E (V m p)
    · rw [List.getD_append _ _ _ _ (by simpa), read_ofFn _ high]
      simp [remap, old, high, pad, readSource]
    · simp only [remap, ite_eq_right old, ite_eq_right high, readSource]
      rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt high),
        List.getD_append_right _ _ _ _ (by simp)]
      simp

theorem compile_run {m p : Nat} (x : Fin (E m) → Bool) (gs : List Gate)
    (ok : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) (tail : List Bool) :
    ∃ t, gs.foldl (fun w g => w ++ [runGate w g]) (List.ofFn (pad (p := p) x) ++ tail) =
        List.ofFn (pad (p := p) x) ++ t ∧
      (gs.map (compileGate (remap m p))).foldl (fun w g => w ++ [runGate w g]) (List.ofFn x ++ tail) =
        List.ofFn x ++ t := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    let b := runGate (List.ofFn (pad (p := p) x) ++ tail) g
    have one := compileGate_run (remap m p) g _ _ (ok g (by simp)) (remap_read x tail)
    obtain ⟨t, left, right⟩ := ih (fun h mem => ok h (by simp [mem])) (tail ++ [b])
    refine ⟨t, ?_, ?_⟩
    · simpa only [List.foldl_cons, List.append_assoc] using left
    · simpa only [List.map_cons, List.foldl_cons, one, List.append_assoc] using right

theorem F_project {m p : Nat} (C : Circuit) (hC : Monotone2 C) :
    ∀ x : Fin (E m) → Bool, C.eval (List.ofFn (pad (p := p) x)) =
      readSource ((Circuit.mk (C.gates.map (compileGate (remap m p))) 0).wires (List.ofFn x))
        (remap m p C.output) := by
  intro x
  have ok (g : Gate) (mem : g ∈ C.gates) : g.op = .and ∨ g.op = .or := (hC g mem).1
  obtain ⟨tail, a, b⟩ := compile_run (p := p) x C.gates ok []
  simp only [List.append_nil] at a b
  change (C.gates.foldl (fun w g => w ++ [runGate w g]) _).getD _ false = readSource
    ((C.gates.map _).foldl (fun w g => w ++ [runGate w g]) _) _
  rw [a, b]
  exact remap_read _ _ _

theorem false_no_clique {m k : Nat} (hk : 3 ≤ k) : ¬ Clique (n := m) k (fun _ => false) := by
  rintro ⟨K, card, adj⟩
  obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  have d : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne d with h | h
  · have a := adj i hi j hj h
    rw [read_ofFn _ (code_lt h j.isLt)] at a
    contradiction
  · have a := adj j hj i hi h
    rw [read_ofFn _ (code_lt h i.isLt)] at a
    contradiction

theorem restrict_clique {m p k : Nat} (hk : 3 ≤ k) (C : Circuit) (hC : Monotone2 C)
    (agrees : ∀ x : Fin (E m) → Bool, C.eval (List.ofFn (pad (p := p) x)) = true ↔ Clique k x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧ ∀ x : Fin (E m) → Bool,
      D.eval (List.ofFn x) = true ↔ Clique k x := by
  generalize ho : remap m p C.output = out
  cases out with
  | inr q =>
    refine ⟨⟨C.gates.map (compileGate (remap m p)),q⟩, ?_, by simp [Circuit.size], ?_⟩
    · intro g hg
      obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hg
      exact compileGate_ok _ g (hC g mem).2
    · intro x
      have h := F_project (p := p) C hC x
      rw [ho] at h
      have eq : C.eval (List.ofFn (pad (p := p) x)) =
          (Circuit.mk (C.gates.map (compileGate (remap m p))) q).eval (List.ofFn x) := h
      rw [← eq]
      exact agrees x
  | inl b =>
    have cv (x : Fin (E m) → Bool) : C.eval (List.ofFn (pad (p := p) x)) = b := by
      simpa only [ho, readSource] using F_project (p := p) C hC x
    cases b with
    | false =>
      refine ⟨⟨[],E m⟩, by intro g hg; simp at hg, by simp [Circuit.size], ?_⟩
      intro x
      have no := agrees x
      rw [cv] at no
      simpa [Circuit.eval, Circuit.wires, List.getD_eq_default (List.ofFn x) false (n := E m) (by simp)] using no
    | true =>
      exact False.elim (false_no_clique hk ((agrees _).mp (cv (fun _ => false))))

theorem E_add (m d : Nat) : E (m+d) = E m + m*d + E d := by
  induction d with
  | zero => simp [E]
  | succ d ih =>
    rw [Nat.add_succ, E_succ, ih, E_succ]
    ring

theorem dimensions {m k : Nat} (hk : 3 ≤ k) (hm : k ≤ m) :
    V m (E k + 1) ≤ (m+1)^2 ∧ E k < E k+1 ∧ E k+1 ≤ E k+1 + E m ∧
      E k+1 + E m < E (V m (E k+1)) := by
  have hprod := Nat.mul_le_mul hm (show k-1 ≤ m by omega)
  have hdiv : 2 * E k ≤ k*(k-1) := by dsimp [E]; omega
  have hsum := E_add m (2*(E k+1))
  have hlarge := Nat.mul_le_mul_right (2*(E k+1)) (show 3 ≤ m by omega)
  dsimp [V] at *
  refine ⟨?_, by omega, by omega, ?_⟩
  · nlinarith only [hprod, hdiv, hm, hk]
  · omega

end PEqualNP.Outside.L_meta_123370

open PEqualNP.Outside.L_meta_123370 in
theorem PEqualNP.Outside.L_meta_123370 :
∀ m k : Nat, 3 ≤ k → k ≤ m →
  let E := fun n : Nat => n * (n - 1) / 2
  let p := E k + 1
  let v := m + 2 * p
  let a := p
  let b := p + E m
  let clique := fun (n : Nat) (x : Fin (E n) → Bool) =>
    ∃ K : Finset (Fin n), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, i.val < j.val →
      (List.ofFn x).getD (E j.val + i.val) false = true
  let wt := fun {n : Nat} (x : Fin n → Bool) => (List.ofFn x).count true
  let pad := fun (x : Fin (E m) → Bool) (z : Fin (E v)) =>
    if hz : z.val < E m then x ⟨z.val, hz⟩ else
      decide (∃ h : Fin p, z.val = E (m + 2*h.val + 1) + (m + 2*h.val))
  v ≤ (m+1)^2 ∧ E k < a ∧ a ≤ b ∧ b < E v ∧
  (∀ x : Fin (E m) → Bool, wt (pad x) = p + wt x ∧ (clique v (pad x) ↔ clique m x)) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ y : Fin (E v) → Bool, a ≤ wt y → wt y ≤ b →
      (C.eval (List.ofFn y) = true ↔ clique v y)) →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size ≤ C.size ∧ ∀ x : Fin (E m) → Bool, (D.eval (List.ofFn x) = true ↔ clique m x)) := by
  intro m k hk hm
  dsimp only
  obtain ⟨hv, ha, hab, hb⟩ := dimensions hk hm
  refine ⟨hv, ha, hab, hb, fun x => ⟨pad_wt x, clique_pad hk x⟩, ?_⟩
  intro C hC band
  apply restrict_clique (p := E k+1) hk C hC
  intro x
  have weight := pad_wt (p := E k+1) x
  have countLe : (List.ofFn x).count true ≤ E m := by
    simpa using List.count_le_length (l := List.ofFn x) (a := true)
  have lower : E k+1 ≤ (List.ofFn (pad (p := E k+1) x)).count true := by omega
  have upper : (List.ofFn (pad (p := E k+1) x)).count true ≤ E k+1+E m := by omega
  exact (band (pad (p := E k+1) x) lower upper).trans (clique_pad hk x)
