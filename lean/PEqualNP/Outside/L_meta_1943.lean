import Mathlib
import PEqualNP.Defs

-- Elementary circuit evaluation and gate assembly follow the checked proof of L-meta-1714.
-- The backward path semantics and their identification with the frontier outputs start in Paths.

namespace PEqualNP.Outside.L_meta_1943.Base

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem ifp {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem ifn {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

theorem difp {α : Type} {c : Prop} [Decidable c] (h : c) {a : c → α} {b : ¬ c → α} :
    dite c a b = a h := by simp [h]

theorem difn {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a : c → α} {b : ¬ c → α} :
    dite c a b = b h := by simp [h]

def fd {α : Type} (F : Gate → List α → α) (X : List α) (gs : List Gate) : List α :=
  gs.foldl (fun w g => w ++ [F g w]) X

theorem fd_len {α : Type} (F : Gate → List α → α) :
    ∀ (gs : List Gate) (X : List α), (fd F X gs).length = X.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro X; simp [fd]
  | cons g gs ih =>
    intro X
    have := ih (X ++ [F g X])
    simp only [fd, List.foldl_cons] at this ⊢
    rw [this]
    simp
    omega

theorem fd_pre {α : Type} (F : Gate → List α → α) :
    ∀ (gs : List Gate) (X : List α) (i : ℕ), i < X.length → (fd F X gs)[i]? = X[i]? := by
  intro gs
  induction gs with
  | nil => intro X i _; simp [fd]
  | cons g gs ih =>
    intro X i hi
    have := ih (X ++ [F g X]) i (by simp; omega)
    simp only [fd, List.foldl_cons] at this ⊢
    rw [this, List.getElem?_append_left hi]

theorem fd_app {α : Type} (F : Gate → List α → α) (X : List α) (gs hs : List Gate) :
    fd F X (gs ++ hs) = fd F (fd F X gs) hs := by
  simp [fd, List.foldl_append]

theorem fd_gate' {α : Type} (F : Gate → List α → α) (dflt : α)
    (hF : ∀ (g : Gate) (w w' : List α),
      (∀ i ∈ g.inputs, w.getD i dflt = w'.getD i dflt) → F g w = F g w')
    (as : List Gate) (g : Gate) (bs : List Gate) (X : List α)
    (hrb : ∀ i ∈ g.inputs, i < X.length + as.length) :
    (fd F X (as ++ g :: bs)).getD (X.length + as.length) dflt = F g (fd F X (as ++ g :: bs)) := by
  have e1 : fd F X (as ++ g :: bs) = fd F (fd F X as ++ [F g (fd F X as)]) bs := by
    simp [fd, List.foldl_append]
  have hWl : (fd F X as).length = X.length + as.length := fd_len F as X
  have key : ∀ i, i < (fd F X as).length + 1 →
      (fd F X (as ++ g :: bs))[i]? = (fd F X as ++ [F g (fd F X as)])[i]? := by
    intro i hi
    rw [e1]
    exact fd_pre F bs _ i (by simp; omega)
  rw [List.getD_eq_getElem?_getD, key _ (by omega), ← hWl,
    List.getElem?_append_right (le_refl _)]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  apply hF
  intro i hi
  have hi' := hrb i hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, key i (by omega),
    List.getElem?_append_left (by omega)]

theorem fd_gate {α : Type} (F : Gate → List α → α) (dflt : α)
    (hF : ∀ (g : Gate) (w w' : List α),
      (∀ i ∈ g.inputs, w.getD i dflt = w'.getD i dflt) → F g w = F g w')
    (gs : List Gate) (X : List α) (j : ℕ) (hj : j < gs.length)
    (hrb : ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < X.length + j) :
    (fd F X gs).getD (X.length + j) dflt = F (gs.getD j ⟨GateOp.or, []⟩) (fd F X gs) := by
  have h1 : gs.take j ++ gs[j] :: gs.drop (j + 1) = gs := by
    rw [← List.drop_eq_getElem_cons hj]
    exact List.take_append_drop j gs
  have h2 : gs.getD j ⟨GateOp.or, []⟩ = gs[j] := by
    simp [List.getD_eq_getElem?_getD, hj]
  have h3 := fd_gate' F dflt hF (gs.take j) gs[j] (gs.drop (j + 1)) X (by
    rw [List.length_take, min_eq_left hj.le, ← h2]
    exact hrb)
  rw [h1, List.length_take, min_eq_left hj.le] at h3
  rw [h2]
  exact h3

def stpF : Gate → List Bool → Bool :=
  fun g w => g.op.eval (g.inputs.map fun i => w.getD i false)

theorem stpF_congr (g : Gate) (w w' : List Bool)
    (h : ∀ i ∈ g.inputs, w.getD i false = w'.getD i false) : stpF g w = stpF g w' := by
  unfold stpF
  rw [List.map_congr_left h]

theorem ld_congr (g : Gate) (w w' : List ℕ)
    (h : ∀ i ∈ g.inputs, w.getD i 0 = w'.getD i 0) : g.lineDegree w = g.lineDegree w' := by
  unfold Gate.lineDegree
  rw [List.map_congr_left h]

theorem getD_snoc {α : Type} (W : List α) (v d : α) (i : ℕ) :
    (W ++ [v]).getD i d = if i = W.length then v else W.getD i d := by
  rcases lt_trichotomy i W.length with h | h | h
  · rw [ifn (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · subst h
    simp [List.getD_eq_getElem?_getD]
  · rw [ifn (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem ev_and (g : Gate) (f : ℕ → Bool) (h : g.op = GateOp.and) :
    (g.op.eval (g.inputs.map f) = true ↔ ∀ i ∈ g.inputs, f i = true) := by
  rw [h]
  simp [GateOp.eval]

theorem ev_or (g : Gate) (f : ℕ → Bool) (h : g.op = GateOp.or) :
    (g.op.eval (g.inputs.map f) = true ↔ ∃ i ∈ g.inputs, f i = true) := by
  rw [h]
  simp [GateOp.eval]

theorem mono : ∀ (gs : List Gate) (W1 W2 : List Bool), W1.length = W2.length →
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    (∀ i, W1.getD i false = true → W2.getD i false = true) →
    ∀ i, (fd stpF W1 gs).getD i false = true → (fd stpF W2 gs).getD i false = true := by
  intro gs
  induction gs with
  | nil => intro W1 W2 _ _ H; simpa [fd] using H
  | cons g gs ih =>
    intro W1 W2 hl hop H
    have := ih (W1 ++ [stpF g W1]) (W2 ++ [stpF g W2]) (by simp [hl])
      (fun g' hg' => hop g' (List.mem_cons_of_mem _ hg')) (by
        intro i
        simp only [getD_snoc, hl]
        split_ifs
        · unfold stpF
          rcases hop g List.mem_cons_self with ha | ho
          · rw [ev_and g _ ha, ev_and g _ ha]
            intro h k hk
            exact H k (h k hk)
          · rw [ev_or g _ ho, ev_or g _ ho]
            rintro ⟨k, hk, h⟩
            exact ⟨k, hk, H k h⟩
        · exact H i)
    simpa only [fd, List.foldl_cons] using this

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD i false = if h : i < n then x ⟨i, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem app_getD {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (i : ℕ) :
    (List.ofFn (Fin.append x y)).getD i false =
      if h : i < n then x ⟨i, h⟩ else if h2 : i - n < m then y ⟨i - n, h2⟩ else false := by
  rw [ofFn_getD]
  by_cases h : i < n
  · rw [difp (by omega), difp h]
    exact Fin.append_left x y ⟨i, h⟩
  · rw [difn h]
    by_cases h2 : i - n < m
    · rw [difp (by omega), difp h2]
      have hh : (⟨i, by omega⟩ : Fin (n + m)) = Fin.natAdd n ⟨i - n, h2⟩ := by
        apply Fin.ext
        show i = n + (i - n)
        omega
      rw [hh, Fin.append_right]
    · rw [difn (by omega), difn h2]

abbrev VV (C : Circuit) (X : List Bool) (w : ℕ) : Bool := (C.wires X).getD w false

abbrev DD (n : ℕ) (mk : Finset ℕ) (C : Circuit) (w : ℕ) : ℕ := (C.lineDegrees n mk).getD w 0

theorem wires_fd (C : Circuit) (X : List Bool) : C.wires X = fd stpF X C.gates := rfl

theorem VV_in (C : Circuit) (X : List Bool) (w : ℕ) (hw : w < X.length) :
    VV C X w = X.getD w false := by
  show (C.wires X).getD w false = X.getD w false
  rw [wires_fd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, fd_pre _ _ _ _ hw]

theorem VV_out (C : Circuit) (X : List Bool) (w : ℕ) (hw : X.length + C.gates.length ≤ w) :
    VV C X w = false := by
  show (C.wires X).getD w false = false
  rw [wires_fd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
    rw [fd_len]; exact hw)]
  rfl

theorem VV_gate (n : ℕ) (C : Circuit) (hrb : ReadsBack n C) (X : List Bool) (hX : X.length = n)
    (j : ℕ) (hj : j < C.gates.length) :
    VV C X (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (VV C X)) := by
  have h := fd_gate stpF false stpF_congr C.gates X j hj (by
    intro i hi
    have := hrb j hj i hi
    rw [hX]
    exact this)
  rw [hX] at h
  exact h

theorem DD_len (n : ℕ) (mk : Finset ℕ) (C : Circuit) :
    (C.lineDegrees n mk).length = n + C.gates.length := by
  have := fd_len Gate.lineDegree C.gates ((List.range n).map fun i => if i ∈ mk then 1 else 0)
  simpa [fd, Circuit.lineDegrees] using this

theorem DD_in (n : ℕ) (mk : Finset ℕ) (C : Circuit) (w : ℕ) (hw : w < n) :
    DD n mk C w = if w ∈ mk then 1 else 0 := by
  show (C.lineDegrees n mk).getD w 0 = _
  unfold Circuit.lineDegrees
  have := fd_pre Gate.lineDegree C.gates
    ((List.range n).map fun i => if i ∈ mk then 1 else 0) w (by simpa using hw)
  unfold fd at this
  rw [List.getD_eq_getElem?_getD, this]
  simp [hw]

theorem DD_out (n : ℕ) (mk : Finset ℕ) (C : Circuit) (w : ℕ) (hw : n + C.gates.length ≤ w) :
    DD n mk C w = 0 := by
  show (C.lineDegrees n mk).getD w 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [DD_len]; exact hw)]
  rfl

theorem DD_gate (n : ℕ) (mk : Finset ℕ) (C : Circuit) (hrb : ReadsBack n C) (j : ℕ)
    (hj : j < C.gates.length) :
    DD n mk C (n + j) = (gateAt C j).lineDegree (C.lineDegrees n mk) := by
  have h := fd_gate Gate.lineDegree 0 ld_congr C.gates
    ((List.range n).map fun i => if i ∈ mk then 1 else 0) j hj (by
    intro i hi
    have := hrb j hj i hi
    simpa using this)
  simp only [List.length_map, List.length_range] at h
  exact h

theorem gate_shape (C : Circuit)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (j : ℕ) (hj : j < C.gates.length) :
    ∃ a b, gateAt C j = ⟨GateOp.and, [a, b]⟩ ∨ gateAt C j = ⟨GateOp.or, [a, b]⟩ := by
  have hmem : gateAt C j ∈ C.gates := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  obtain ⟨hop, hlen⟩ := hg _ hmem
  obtain ⟨a, b, hins⟩ := List.length_eq_two.mp hlen
  refine ⟨a, b, ?_⟩
  have e : gateAt C j = ⟨(gateAt C j).op, (gateAt C j).inputs⟩ := rfl
  rcases hop with h | h
  · left
    rw [e, h, hins]
  · right
    rw [e, h, hins]

theorem V_and (n : ℕ) (C : Circuit) (hrb : ReadsBack n C) (X : List Bool) (hX : X.length = n)
    (j : ℕ) (hj : j < C.gates.length) (a b : ℕ) (h : gateAt C j = ⟨GateOp.and, [a, b]⟩) :
    VV C X (n + j) = (VV C X a && VV C X b) := by
  rw [VV_gate n C hrb X hX j hj, h]
  simp [GateOp.eval]

theorem V_or (n : ℕ) (C : Circuit) (hrb : ReadsBack n C) (X : List Bool) (hX : X.length = n)
    (j : ℕ) (hj : j < C.gates.length) (a b : ℕ) (h : gateAt C j = ⟨GateOp.or, [a, b]⟩) :
    VV C X (n + j) = (VV C X a || VV C X b) := by
  rw [VV_gate n C hrb X hX j hj, h]
  simp [GateOp.eval]

theorem D_and (n : ℕ) (mk : Finset ℕ) (C : Circuit) (hrb : ReadsBack n C)
    (j : ℕ) (hj : j < C.gates.length) (a b : ℕ) (h : gateAt C j = ⟨GateOp.and, [a, b]⟩) :
    DD n mk C (n + j) = DD n mk C a + DD n mk C b := by
  rw [DD_gate n mk C hrb j hj, h]
  unfold Gate.lineDegree
  split_ifs with hc
  · simp
  · exact absurd rfl hc

theorem D_or (n : ℕ) (mk : Finset ℕ) (C : Circuit) (hrb : ReadsBack n C)
    (j : ℕ) (hj : j < C.gates.length) (a b : ℕ) (h : gateAt C j = ⟨GateOp.or, [a, b]⟩) :
    DD n mk C (n + j) = max (DD n mk C a) (DD n mk C b) := by
  rw [DD_gate n mk C hrb j hj, h]
  simp [Gate.lineDegree]

theorem indep (n : ℕ) (mk : Finset ℕ) (C : Circuit)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hrb : ReadsBack n C) (X X' : List Bool) (hX : X.length = n) (hX' : X'.length = n)
    (hag : ∀ i, i < n → i ∉ mk → X.getD i false = X'.getD i false) :
    ∀ w, DD n mk C w = 0 → VV C X w = VV C X' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hd
    by_cases h1 : w < n
    · rw [DD_in n mk C w h1] at hd
      have hwm : w ∉ mk := by
        intro hc
        rw [ifp hc] at hd
        omega
      rw [VV_in C X w (by omega), VV_in C X' w (by omega)]
      exact hag w h1 hwm
    · by_cases h2 : w < n + C.gates.length
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < C.gates.length := by omega
        obtain ⟨a, b, hab | hab⟩ := gate_shape C hg j hj
        · have ha : a < n + j := hrb j hj a (by simp [hab])
          have hb : b < n + j := hrb j hj b (by simp [hab])
          rw [D_and n mk C hrb j hj a b hab] at hd
          rw [V_and n C hrb X hX j hj a b hab, V_and n C hrb X' hX' j hj a b hab,
            ih a ha (by omega), ih b hb (by omega)]
        · have ha : a < n + j := hrb j hj a (by simp [hab])
          have hb : b < n + j := hrb j hj b (by simp [hab])
          rw [D_or n mk C hrb j hj a b hab] at hd
          have l1 := le_max_left (DD n mk C a) (DD n mk C b)
          have l2 := le_max_right (DD n mk C a) (DD n mk C b)
          rw [V_or n C hrb X hX j hj a b hab, V_or n C hrb X' hX' j hj a b hab,
            ih a ha (by omega), ih b hb (by omega)]
      · rw [VV_out C X w (by omega), VV_out C X' w (by omega)]

abbrev E (N : ℕ) (C : Circuit) (x y : Fin N → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn (Fin.append x y))).getD w false

abbrev dL (N : ℕ) (C : Circuit) (w : ℕ) : ℕ :=
  (C.lineDegrees (N + N) (Finset.Ico N (N + N))).getD w 0

abbrev dP (N : ℕ) (C : Circuit) (w : ℕ) : ℕ :=
  (C.lineDegrees (N + N) (Finset.range N)).getD w 0

theorem E_mono (N : ℕ) (C : Circuit) (hm : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x : Fin N → Bool) (y : Fin N → Bool) (w : ℕ)
    (h : E N C x (fun _ => false) w = true) : E N C x y w = true := by
  unfold E at h ⊢
  rw [wires_fd] at h ⊢
  refine mono C.gates _ _ (by simp) hm ?_ w h
  intro i
  rw [app_getD, app_getD]
  split_ifs <;> simp

theorem E_indep_y (N : ℕ) (C : Circuit)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hrb : ReadsBack (N + N) C) (x : Fin N → Bool) (w : ℕ) (hd : dL N C w = 0)
    (y y' : Fin N → Bool) : E N C x y w = E N C x y' w :=
  indep (N + N) (Finset.Ico N (N + N)) C hg hrb _ _ (by simp) (by simp) (fun i hi hni => by
    have hiN : i < N := by
      by_contra hc
      exact hni (Finset.mem_Ico.mpr ⟨by omega, hi⟩)
    rw [app_getD, app_getD, difp hiN, difp hiN]) w hd

theorem E_indep_x (N : ℕ) (C : Circuit)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hrb : ReadsBack (N + N) C) (y : Fin N → Bool) (w : ℕ) (hd : dP N C w = 0)
    (x x' : Fin N → Bool) : E N C x y w = E N C x' y w :=
  indep (N + N) (Finset.range N) C hg hrb _ _ (by simp) (by simp) (fun i _ hni => by
    have hiN : ¬ i < N := fun hc => hni (Finset.mem_range.mpr hc)
    rw [app_getD, app_getD, difn hiN, difn hiN]) w hd

theorem E_pt (N : ℕ) (C : Circuit) (x y : Fin N → Bool) (w : ℕ) (hw : w < N) :
    E N C x y w = x ⟨w, hw⟩ := by
  show VV C (List.ofFn (Fin.append x y)) w = _
  rw [VV_in C (List.ofFn (Fin.append x y)) w (by rw [List.length_ofFn]; omega), app_getD, difp hw]

theorem dL_in (N : ℕ) (C : Circuit) (w : ℕ) (hw : w < N + N) :
    dL N C w = if N ≤ w then 1 else 0 := by
  have := DD_in (N + N) (Finset.Ico N (N + N)) C w hw
  show DD (N + N) (Finset.Ico N (N + N)) C w = _
  rw [this]
  simp [hw]

theorem dP_in (N : ℕ) (C : Circuit) (w : ℕ) (hw : w < N + N) :
    dP N C w = if w < N then 1 else 0 := by
  have := DD_in (N + N) (Finset.range N) C w hw
  show DD (N + N) (Finset.range N) C w = _
  rw [this]
  simp

abbrev XV (N : ℕ) (G : List Gate) (x : Fin N → Bool) (i : ℕ) : Bool :=
  ((⟨G, 0⟩ : Circuit).wires (List.ofFn x)).getD i false

abbrev WFX (N : ℕ) (G : List Gate) : Prop :=
  (∀ g ∈ G, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
    ReadsBack N ⟨G, 0⟩

abbrev Has (N : ℕ) (G : List Gate) (f : (Fin N → Bool) → Bool) : Prop :=
  ∃ i, i < N + G.length ∧ ∀ x, XV N G x i = f x

abbrev Good (N : ℕ) (G : List Gate) (f : (Fin N → Bool) → Bool) : Prop :=
  f = (fun _ => false) ∨ f = (fun _ => true) ∨ Has N G f

theorem XV_in (N : ℕ) (G : List Gate) (x : Fin N → Bool) (w : ℕ) (hw : w < N) :
    XV N G x w = x ⟨w, hw⟩ := by
  show VV ⟨G, 0⟩ (List.ofFn x) w = _
  rw [VV_in ⟨G, 0⟩ (List.ofFn x) w (by rw [List.length_ofFn]; exact hw), ofFn_getD, difp hw]

theorem XV_snoc (N : ℕ) (G : List Gate) (g : Gate) (x : Fin N → Bool) (k : ℕ) :
    XV N (G ++ [g]) x k =
      if k = N + G.length then stpF g (fd stpF (List.ofFn x) G) else XV N G x k := by
  show (fd stpF (List.ofFn x) (G ++ [g])).getD k false =
    if k = N + G.length then stpF g (fd stpF (List.ofFn x) G)
    else (fd stpF (List.ofFn x) G).getD k false
  rw [fd_app]
  show ((fd stpF (List.ofFn x) G) ++ [stpF g (fd stpF (List.ofFn x) G)]).getD k false = _
  rw [getD_snoc, fd_len, List.length_ofFn]

theorem has_in (N : ℕ) (C : Circuit) (G : List Gate) (w : ℕ) (y0 : Fin N → Bool)
    (hw : w < N + N) (hd : dL N C w = 0) : Has N G (fun x => E N C x y0 w) := by
  have hwN : w < N := by
    rw [dL_in N C w hw] at hd
    by_contra hc
    rw [ifp (by omega)] at hd
    omega
  refine ⟨w, by omega, fun x => ?_⟩
  show XV N G x w = E N C x y0 w
  rw [XV_in N G x w hwN, E_pt N C x y0 w hwN]

theorem has_op (N : ℕ) (G : List Gate) (hW : WFX N G) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (f g : (Fin N → Bool) → Bool)
    (hf : Has N G f) (hg : Has N G g) :
    ∃ G', WFX N G' ∧ G'.length = G.length + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
      Has N G' (fun x => op.eval [f x, g x]) := by
  obtain ⟨i, hi, hfi⟩ := hf
  obtain ⟨j, hj, hgj⟩ := hg
  refine ⟨G ++ [⟨op, [i, j]⟩], ⟨?_, ?_⟩, by simp, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact hW.1 g' h
    · rw [List.mem_singleton] at h
      rw [h]
      exact ⟨hop, rfl⟩
  · intro j' hj' a ha
    by_cases hlt : j' < G.length
    · have e : gateAt ⟨G ++ [⟨op, [i, j]⟩], 0⟩ j' = gateAt ⟨G, 0⟩ j' := by
        show (G ++ [(⟨op, [i, j]⟩ : Gate)]).getD j' _ = G.getD j' _
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt]
      rw [e] at ha
      exact hW.2 j' hlt a ha
    · have hj'' : j' = G.length := by
        have : j' < G.length + 1 := by simpa using hj'
        omega
      rw [hj''] at ha ⊢
      have e : gateAt ⟨G ++ [⟨op, [i, j]⟩], 0⟩ G.length = ⟨op, [i, j]⟩ := by
        show (G ++ [(⟨op, [i, j]⟩ : Gate)]).getD G.length _ = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      rw [e] at ha
      simp at ha
      rcases ha with h | h
      · rw [h]; omega
      · rw [h]; omega
  · rintro h ⟨k, hk, hkk⟩
    refine ⟨k, by simp; omega, fun x => ?_⟩
    rw [XV_snoc, ifn (by omega)]
    exact hkk x
  · refine ⟨N + G.length, by simp, fun x => ?_⟩
    rw [XV_snoc, ifp rfl]
    have e1 := hfi x
    have e2 := hgj x
    show op.eval [XV N G x i, XV N G x j] = op.eval [f x, g x]
    rw [e1, e2]

theorem has_and (N : ℕ) (G : List Gate) (hW : WFX N G) (f g : (Fin N → Bool) → Bool)
    (hf : Has N G f) (hg : Has N G g) :
    ∃ G', WFX N G' ∧ G'.length = G.length + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
      Has N G' (fun x => f x && g x) := by
  obtain ⟨G', h1, h2, h3, h4⟩ := has_op N G hW GateOp.and (Or.inl rfl) f g hf hg
  refine ⟨G', h1, h2, h3, ?_⟩
  have e : (fun x => GateOp.and.eval [f x, g x]) = (fun x => f x && g x) := by
    funext x
    simp [GateOp.eval]
  rw [← e]
  exact h4

theorem has_or (N : ℕ) (G : List Gate) (hW : WFX N G) (f g : (Fin N → Bool) → Bool)
    (hf : Has N G f) (hg : Has N G g) :
    ∃ G', WFX N G' ∧ G'.length = G.length + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
      Has N G' (fun x => f x || g x) := by
  obtain ⟨G', h1, h2, h3, h4⟩ := has_op N G hW GateOp.or (Or.inr rfl) f g hf hg
  refine ⟨G', h1, h2, h3, ?_⟩
  have e : (fun x => GateOp.or.eval [f x, g x]) = (fun x => f x || g x) := by
    funext x
    simp [GateOp.eval]
  rw [← e]
  exact h4

theorem good_lift (N : ℕ) (G G' : List Gate) (f : (Fin N → Bool) → Bool)
    (h : ∀ h, Has N G h → Has N G' h) (hf : Good N G f) : Good N G' f := by
  rcases hf with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (h f h1))

theorem good_or (N : ℕ) (G : List Gate) (hW : WFX N G) (f g : (Fin N → Bool) → Bool)
    (hf : Good N G f) (hg : Good N G g) :
    ∃ G', WFX N G' ∧ G'.length ≤ G.length + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
      Good N G' (fun x => f x || g x) := by
  rcases hf with hf | hf | hf
  · have e : (fun x => f x || g x) = g := by
      funext x
      rw [hf]
      simp
    refine ⟨G, hW, by omega, fun h hh => hh, ?_⟩
    rw [e]
    exact hg
  · have e : (fun x => f x || g x) = (fun _ => true) := by
      funext x
      rw [hf]
      simp
    exact ⟨G, hW, by omega, fun h hh => hh, Or.inr (Or.inl e)⟩
  · rcases hg with hg | hg | hg
    · have e : (fun x => f x || g x) = f := by
        funext x
        rw [hg]
        simp
      refine ⟨G, hW, by omega, fun h hh => hh, ?_⟩
      rw [e]
      exact Or.inr (Or.inr hf)
    · have e : (fun x => f x || g x) = (fun _ => true) := by
        funext x
        rw [hg]
        simp
      exact ⟨G, hW, by omega, fun h hh => hh, Or.inr (Or.inl e)⟩
    · obtain ⟨G', h1, h2, h3, h4⟩ := has_or N G hW f g hf hg
      exact ⟨G', h1, by omega, h3, Or.inr (Or.inr h4)⟩

theorem good_and (N : ℕ) (G : List Gate) (hW : WFX N G) (f s : (Fin N → Bool) → Bool)
    (hf : Good N G f) (hs : Has N G s) :
    ∃ G', WFX N G' ∧ G'.length ≤ G.length + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
      Good N G' (fun x => f x && s x) := by
  rcases hf with hf | hf | hf
  · have e : (fun x => f x && s x) = (fun _ => false) := by
      funext x
      rw [hf]
      simp
    exact ⟨G, hW, by omega, fun h hh => hh, Or.inl e⟩
  · have e : (fun x => f x && s x) = s := by
      funext x
      rw [hf]
      simp
    refine ⟨G, hW, by omega, fun h hh => hh, ?_⟩
    rw [e]
    exact Or.inr (Or.inr hs)
  · obtain ⟨G', h1, h2, h3, h4⟩ := has_and N G hW f s hf hs
    exact ⟨G', h1, by omega, h3, Or.inr (Or.inr h4)⟩

def cx (N : ℕ) (C : Circuit) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if dL N C (N + N + i) = 0 then 1 else 0

def cm (N : ℕ) (C : Circuit) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if 0 < dP N C (N + N + i) ∧ 0 < dL N C (N + N + i) then 1 else 0

theorem cx_succ (N : ℕ) (C : Circuit) (k : ℕ) :
    cx N C (k + 1) = cx N C k + if dL N C (N + N + k) = 0 then 1 else 0 := by
  unfold cx
  rw [Finset.sum_range_succ]

theorem cm_succ (N : ℕ) (C : Circuit) (k : ℕ) :
    cm N C (k + 1) =
      cm N C k + if 0 < dP N C (N + N + k) ∧ 0 < dL N C (N + N + k) then 1 else 0 := by
  unfold cm
  rw [Finset.sum_range_succ]

theorem ncx (N : ℕ) (C : Circuit) :
    Set.ncard {j : ℕ | j < C.gates.length ∧ dL N C (N + N + j) = 0} = cx N C C.gates.length := by
  have e : {j : ℕ | j < C.gates.length ∧ dL N C (N + N + j) = 0} =
      ↑((Finset.range C.gates.length).filter (fun j => dL N C (N + N + j) = 0)) := by
    ext j
    simp
  rw [e, Set.ncard_coe_finset]
  exact Finset.card_filter _ _

theorem ncm (N : ℕ) (C : Circuit) :
    Set.ncard {j : ℕ | j < C.gates.length ∧ 0 < dP N C (N + N + j) ∧ 0 < dL N C (N + N + j)} =
      cm N C C.gates.length := by
  have e : {j : ℕ | j < C.gates.length ∧ 0 < dP N C (N + N + j) ∧ 0 < dL N C (N + N + j)} =
      ↑((Finset.range C.gates.length).filter
        (fun j => 0 < dP N C (N + N + j) ∧ 0 < dL N C (N + N + j))) := by
    ext j
    simp
  rw [e, Set.ncard_coe_finset]
  exact Finset.card_filter _ _

theorem base (N : ℕ) (C : Circuit)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hrb : ReadsBack (N + N) C) :
    ∀ k, k ≤ C.gates.length → ∃ G, WFX N G ∧ G.length ≤ cx N C k ∧
      ∀ w, w < N + N + k → dL N C w = 0 → Has N G (fun x => E N C x (fun _ => false) w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], ⟨by simp, ?_⟩, by simp, ?_⟩
    · intro j hj
      simp at hj
    · intro w hw hd
      exact has_in N C [] w _ (by omega) hd
  | succ k ih =>
    intro hk
    obtain ⟨G, hW, hlen, hhas⟩ := ih (by omega)
    have hj : k < C.gates.length := by omega
    by_cases hd0 : dL N C (N + N + k) = 0
    · obtain ⟨a, b, hab | hab⟩ := gate_shape C hg k hj
      · have ha : a < N + N + k := hrb k hj a (by simp [hab])
        have hb : b < N + N + k := hrb k hj b (by simp [hab])
        have hdd : dL N C (N + N + k) = dL N C a + dL N C b :=
          D_and (N + N) (Finset.Ico N (N + N)) C hrb k hj a b hab
        obtain ⟨G', h1, h2, h3, h4⟩ := has_and N G hW _ _ (hhas a ha (by omega))
          (hhas b hb (by omega))
        refine ⟨G', h1, ?_, ?_⟩
        · rw [cx_succ, ifp hd0]
          omega
        · intro w hw hd
          by_cases hwk : w = N + N + k
          · have e : (fun x => E N C x (fun _ => false) w) =
                (fun x => E N C x (fun _ => false) a && E N C x (fun _ => false) b) := by
              funext x
              rw [hwk]
              exact V_and (N + N) C hrb _ (by simp) k hj a b hab
            rw [e]
            exact h4
          · exact h3 _ (hhas w (by omega) hd)
      · have ha : a < N + N + k := hrb k hj a (by simp [hab])
        have hb : b < N + N + k := hrb k hj b (by simp [hab])
        have hdd : dL N C (N + N + k) = max (dL N C a) (dL N C b) :=
          D_or (N + N) (Finset.Ico N (N + N)) C hrb k hj a b hab
        have l1 := le_max_left (dL N C a) (dL N C b)
        have l2 := le_max_right (dL N C a) (dL N C b)
        obtain ⟨G', h1, h2, h3, h4⟩ := has_or N G hW _ _ (hhas a ha (by omega))
          (hhas b hb (by omega))
        refine ⟨G', h1, ?_, ?_⟩
        · rw [cx_succ, ifp hd0]
          omega
        · intro w hw hd
          by_cases hwk : w = N + N + k
          · have e : (fun x => E N C x (fun _ => false) w) =
                (fun x => E N C x (fun _ => false) a || E N C x (fun _ => false) b) := by
              funext x
              rw [hwk]
              exact V_or (N + N) C hrb _ (by simp) k hj a b hab
            rw [e]
            exact h4
          · exact h3 _ (hhas w (by omega) hd)
    · refine ⟨G, hW, ?_, ?_⟩
      · rw [cx_succ, ifn hd0]
        omega
      · intro w hw hd
        have hwk : w ≠ N + N + k := by
          intro hc
          rw [hc] at hd
          exact hd0 hd
        exact hhas w (by omega) hd

open Classical in
noncomputable def phf (N : ℕ) (G : List Gate) (acc : ℕ → (Fin N → Bool) → Bool) (h : ℕ) : ℕ :=
  if acc h = (fun _ => false) then N + G.length
  else if hh : Has N G (acc h) then Classical.choose hh else 0

theorem phf_spec (N : ℕ) (G : List Gate) (acc : ℕ → (Fin N → Bool) → Bool) (h : ℕ)
    (x : Fin N → Bool) (hg : Good N G (acc h)) :
    (acc h = (fun _ => true) ∨ XV N G x (phf N G acc h) = true) ↔ acc h x = true := by
  unfold phf
  by_cases hf : acc h = (fun _ => false)
  · rw [ifp hf]
    have hx : XV N G x (N + G.length) = false :=
      VV_out ⟨G, 0⟩ (List.ofFn x) _ (by simp)
    rw [hx]
    constructor
    · rintro (h1 | h1)
      · rw [h1]
      · simp at h1
    · intro h1
      rw [hf] at h1
      simp at h1
  · rw [ifn hf]
    rcases hg with h1 | h1 | h1
    · exact absurd h1 hf
    · constructor
      · intro _
        rw [h1]
      · intro _
        exact Or.inl h1
    · rw [difp h1]
      have hs := (Classical.choose_spec h1).2 x
      rw [hs]
      constructor
      · rintro (h2 | h2)
        · rw [h2]
        · exact h2
      · intro h2
        exact Or.inr h2

abbrev Fr (N : ℕ) (C : Circuit) (h : ℕ) : Prop :=
  dP N C h = 0 ∧ 0 < dL N C h ∧ ∃ j, j < C.gates.length ∧ h ∈ (gateAt C j).inputs ∧
    0 < dP N C (N + N + j) ∧ 0 < dL N C (N + N + j)

end PEqualNP.Outside.L_meta_1943.Base

namespace PEqualNP.Outside.L_meta_1943.Paths
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943.Base
open scoped Classical

structure Network (N : ℕ) where
  circuit : Circuit
  binary : ∀ g ∈ circuit.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length=2
  back : ReadsBack (N+N) circuit
  products : ∀ j < circuit.gates.length, (gateAt circuit j).op = GateOp.and →
    (∃ i ∈ (gateAt circuit j).inputs, dL N circuit i = 0) ∨
    ∀ h ∈ (gateAt circuit j).inputs, dP N circuit h = 0

namespace Network
variable {N : ℕ} (A : Network N)

abbrev wire (j : ℕ) := N+N+j
abbrev mixed (w : ℕ) := 0<dP N A.circuit w ∧ 0<dL N A.circuit w
abbrev guard (x : Fin N → Bool) (j u : ℕ) :=
  (gateAt A.circuit j).op = GateOp.or ∨
  ∀ i ∈ (gateAt A.circuit j).inputs, i ≠ u → E N A.circuit x (fun _ => false) i = true

def Step (k : ℕ) (x : Fin N → Bool) (u v : ℕ) : Prop :=
  ∃ j < A.circuit.gates.length, k≤j ∧ v=wire (N:=N) j ∧ A.mixed v ∧
    u ∈ (gateAt A.circuit j).inputs ∧ A.guard x j u

abbrev Path (k : ℕ) (x : Fin N → Bool) := Relation.ReflTransGen (A.Step k x)

noncomputable def coeff (k w : ℕ) (x : Fin N → Bool) : Bool :=
  decide (0<dL N A.circuit w ∧ A.Path k x w A.circuit.output)

theorem positive_step {k : ℕ} {x : Fin N → Bool} {u v : ℕ} (s : A.Step k x u v) : u<v := by
  obtain ⟨j,hj,_,rfl,_,mem,_⟩ := s
  exact A.back j hj u mem

theorem path_order {k : ℕ} {x : Fin N → Bool} {w z : ℕ} (h : A.Path k x w z) : w≤z := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (A.positive_step step).le

theorem weaken {k : ℕ} {x : Fin N → Bool} {u v : ℕ} (h : A.Path (k+1) x u v) : A.Path k x u v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨j,hj,bound,rest⟩ := h
    exact ih.tail ⟨j,hj,by omega,rest⟩

theorem after {k : ℕ} {x : Fin N → Bool} {u v : ℕ} (start : wire (N:=N) k ≤ u)
    (h : A.Path k x u v) : A.Path (k+1) x u v := by
  induction h with
  | refl => exact .refl
  | tail tail step ih =>
    obtain ⟨j,hj,_,rfl,mix,mem,guard⟩ := step
    have earlier := A.back j hj _ mem
    have order := A.path_order tail
    exact ih.tail ⟨j,hj,by dsimp [wire] at start; omega,rfl,mix,mem,guard⟩

theorem path_step (k : ℕ) (x : Fin N → Bool) (w z : ℕ) :
    A.Path k x w z ↔ A.Path (k+1) x w z ∨
      (k<A.circuit.gates.length ∧ A.mixed (wire (N:=N) k) ∧ w ∈ (gateAt A.circuit k).inputs ∧
        A.guard x k w ∧ A.Path (k+1) x (wire (N:=N) k) z) := by
  constructor
  · intro path
    rcases path.cases_head with rfl | ⟨v,step,tail⟩
    · exact Or.inl .refl
    obtain ⟨j,hj,lo,rfl,mix,mem,ok⟩ := step
    have more := A.after (by dsimp [wire]; omega : wire (N:=N) k ≤ wire (N:=N) j) tail
    rcases Nat.eq_or_lt_of_le lo with rfl | later
    · exact Or.inr ⟨hj,mix,mem,ok,more⟩
    · exact Or.inl (more.head ⟨j,hj,later,rfl,mix,mem,ok⟩)
  · rintro (path | ⟨valid,mix,mem,ok,tail⟩)
    · exact A.weaken path
    · exact (A.weaken tail).head ⟨k,valid,le_rfl,rfl,mix,mem,ok⟩

theorem final_path (x : Fin N → Bool) (w z : ℕ) :
    A.Path A.circuit.gates.length x w z ↔ w=z := by
  constructor
  · intro path
    rcases path.cases_head with eq | ⟨v,⟨j,hj,bound,_⟩,_⟩
    · exact eq
    · omega
  · rintro rfl; exact .refl

theorem coeff_step (k w : ℕ) (x : Fin N → Bool) (valid : k<A.circuit.gates.length) :
    A.coeff k w x = true ↔ A.coeff (k+1) w x = true ∨
      0<dL N A.circuit w ∧ A.mixed (wire (N:=N) k) ∧ w ∈ (gateAt A.circuit k).inputs ∧
        A.guard x k w ∧ A.coeff (k+1) (wire (N:=N) k) x = true := by
  simp only [coeff,decide_eq_true_eq]
  rw [A.path_step]
  exact ⟨fun ⟨l,h⟩ => h.elim (fun p => Or.inl ⟨l,p⟩)
    (fun ⟨_,m,mem,g,p⟩ => Or.inr ⟨l,m,mem,g,m.2,p⟩),
    fun h => h.elim (fun ⟨l,p⟩ => ⟨l,Or.inl p⟩)
      (fun ⟨l,m,mem,g,_,p⟩ => ⟨l,Or.inr ⟨valid,m,mem,g,p⟩⟩)⟩

theorem product_shape {j a b : ℕ} (valid : j<A.circuit.gates.length)
    (mix : A.mixed (wire (N:=N) j)) (shape : gateAt A.circuit j = ⟨.and,[a,b]⟩) :
    (dL N A.circuit a=0 ∧ 0<dL N A.circuit b) ∨
      (dL N A.circuit b=0 ∧ 0<dL N A.circuit a) := by
  have l : dL N A.circuit (wire (N:=N) j) = dL N A.circuit a+dL N A.circuit b := D_and (N+N) (Finset.Ico N (N+N)) A.circuit A.back j valid a b shape
  have p : dP N A.circuit (wire (N:=N) j) = dP N A.circuit a+dP N A.circuit b := D_and (N+N) (Finset.range N) A.circuit A.back j valid a b shape
  obtain ⟨mp,ml⟩ := mix
  rcases A.products j valid (by simp [shape]) with ⟨i,mem,zero⟩ | both
  · simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inl ⟨zero,by omega⟩
    · exact Or.inr ⟨zero,by omega⟩
  · have z1 := both a (by simp [shape])
    have z2 := both b (by simp [shape])
    omega


theorem location {w : ℕ} (mix : A.mixed w) : ∃ j < A.circuit.gates.length, w=wire (N:=N) j := by
  obtain ⟨p,l⟩ := mix
  have start : N+N ≤ w := by
    by_contra bad
    have small : w<N+N := by omega
    have dl := dL_in N A.circuit w small
    have dp := dP_in N A.circuit w small
    by_cases left : w<N
    · rw [ifn (by omega)] at dl; omega
    · rw [ifn left] at dp; omega
  have finish : w<N+N+A.circuit.gates.length := by
    by_contra no
    have zero : dL N A.circuit w=0 := DD_out _ _ _ _ (by omega)
    omega
  exact ⟨w-(N+N),by omega,by dsimp [wire]; omega⟩

theorem step_sound {x y : Fin N → Bool} {u v : ℕ} (step : A.Step 0 x u v)
    (on : E N A.circuit x y u = true) : E N A.circuit x y v = true := by
  obtain ⟨j,valid,_,rfl,_,mem,gate⟩ := step
  obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary j valid
  · have all (i : ℕ) (hi : i ∈ (gateAt A.circuit j).inputs) : E N A.circuit x y i = true := by
      by_cases same : i=u
      · exact same ▸ on
      · have other := gate.resolve_left (by simp [mul])
        exact E_mono N A.circuit (fun g h => (A.binary g h).1) x y i (other i hi same)
    rw [show E N A.circuit x y (wire (N:=N) j) = _ from
      V_and _ _ A.back _ (by simp) j valid a b mul,Bool.and_eq_true]
    exact ⟨all a (by simp [mul]),all b (by simp [mul])⟩
  · rw [show E N A.circuit x y (wire (N:=N) j) = _ from
      V_or _ _ A.back _ (by simp) j valid a b add,Bool.or_eq_true]
    simp only [add,List.mem_cons,List.not_mem_nil,or_false] at mem
    exact mem.elim (fun eq => Or.inl (eq ▸ on)) (fun eq => Or.inr (eq ▸ on))

theorem path_sound {x y : Fin N → Bool} {u v : ℕ} (path : A.Path 0 x u v)
    (on : E N A.circuit x y u = true) : E N A.circuit x y v = true := by
  induction path with
  | refl => exact on
  | tail _ step ih => exact A.step_sound step ih

theorem and_operands {j a b : ℕ} (valid : j<A.circuit.gates.length) (mix : A.mixed (wire (N:=N) j))
    (mul : gateAt A.circuit j=⟨.and,[a,b]⟩) :
    ∃ s u, dL N A.circuit s=0 ∧ 0<dL N A.circuit u ∧
      ((s=a ∧ u=b) ∨ (s=b ∧ u=a)) := by
  rcases A.product_shape valid mix mul with h | h
  · exact ⟨a,b,h.1,h.2,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨b,a,h.1,h.2,Or.inr ⟨rfl,rfl⟩⟩

theorem and_guard (x : Fin N → Bool) {j a b s u : ℕ} (mul : gateAt A.circuit j=⟨.and,[a,b]⟩)
    (different : s≠u) (shape : (s=a ∧ u=b) ∨ (s=b ∧ u=a)) :
    A.guard x j u ↔ E N A.circuit x (fun _ => false) s=true := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [guard,mul,different]

theorem changed_child {x y : Fin N → Bool} {j : ℕ} (valid : j<A.circuit.gates.length)
    (mix : A.mixed (wire (N:=N) j)) (now : E N A.circuit x y (wire (N:=N) j)=true)
    (before : E N A.circuit x (fun _ => false) (wire (N:=N) j)=false) :
    ∃ u ∈ (gateAt A.circuit j).inputs, E N A.circuit x y u=true ∧
      E N A.circuit x (fun _ => false) u=false ∧ A.guard x j u := by
  obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary j valid
  · obtain ⟨s,u,zero,pos,shape⟩ := A.and_operands valid mix mul
    have val (z : Fin N → Bool) : E N A.circuit x z (wire (N:=N) j) =
        (E N A.circuit x z s && E N A.circuit x z u) := by
      have h := V_and (N+N) A.circuit A.back (List.ofFn (Fin.append x z)) (by simp) j valid a b mul
      rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact h.trans (Bool.and_comm ..)
    rw [val,Bool.and_eq_true] at now
    have base : E N A.circuit x (fun _ => false) s=true :=
      (E_indep_y N A.circuit A.binary A.back x s zero _ y).trans now.1
    rw [val,base,Bool.true_and] at before
    have ne : s ≠ u := fun eq => by rw [eq] at zero; omega
    exact ⟨u,by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mul],
      now.2,before,(A.and_guard x mul ne shape).mpr base⟩
  · have val (z : Fin N → Bool) : E N A.circuit x z (wire (N:=N) j) =
        (E N A.circuit x z a || E N A.circuit x z b) :=
      V_or (N+N) A.circuit A.back (List.ofFn (Fin.append x z)) (by simp) j valid a b add
    rw [val,Bool.or_eq_true] at now
    rw [val,Bool.or_eq_false_iff] at before
    rcases now with ha | hb
    · exact ⟨a,by simp [add],ha,before.1,Or.inl (by simp [add])⟩
    · exact ⟨b,by simp [add],hb,before.2,Or.inl (by simp [add])⟩

theorem trace {x y : Fin N → Bool} (w : ℕ) (mix : A.mixed w) (now : E N A.circuit x y w=true)
    (before : E N A.circuit x (fun _ => false) w=false) :
    ∃ h, Fr N A.circuit h ∧ E N A.circuit (fun _ => false) y h=true ∧ A.Path 0 x h w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  obtain ⟨j,valid,eq⟩ := A.location mix
  obtain ⟨u,mem,on,off,ok⟩ := A.changed_child valid (eq ▸ mix) (eq ▸ now) (eq ▸ before)
  have degree : 0<dL N A.circuit u := by
    by_contra low
    have stable := E_indep_y N A.circuit A.binary A.back x u (by omega) y (fun _ => false)
    rw [on,off] at stable
    contradiction
  have step : A.Step 0 x u w := ⟨j,valid,Nat.zero_le _,eq,mix,mem,ok⟩
  by_cases pure : dP N A.circuit u=0
  · exact ⟨u,⟨pure,degree,j,valid,mem,(show A.mixed (wire j) by rw [←eq]; exact mix)⟩,
      (E_indep_x N A.circuit A.binary A.back y u pure _ x).trans on,.single step⟩
  · obtain ⟨h,fr,val,path⟩ := ih u (A.positive_step step) ⟨by omega,degree⟩ on off
    exact ⟨h,fr,val,path.tail step⟩

theorem decomposition (out : A.mixed A.circuit.output) (x y : Fin N → Bool) :
    E N A.circuit x y A.circuit.output=true ↔ E N A.circuit x (fun _ => false) A.circuit.output=true ∨
      ∃ h, Fr N A.circuit h ∧ E N A.circuit (fun _ => false) y h=true ∧ A.coeff 0 h x=true := by
  constructor
  · intro on
    cases h : E N A.circuit x (fun _ => false) A.circuit.output with
    | true => exact Or.inl rfl
    | false =>
      obtain ⟨w,fr,val,path⟩ := A.trace _ out on h
      exact Or.inr ⟨w,fr,val,by simpa [coeff] using And.intro fr.2.1 path⟩
  · rintro (base | ⟨w,fr,val,pc⟩)
    · exact E_mono N A.circuit (fun g h => (A.binary g h).1) x y _ base
    · have path := (of_decide_eq_true pc).2
      exact A.path_sound path ((E_indep_x N A.circuit A.binary A.back y w fr.1 x _).trans val)

theorem coeff_off {k w : ℕ} (inactive : ¬0<dL N A.circuit w) :
    A.coeff k w = fun _ => false := by
  funext x
  exact decide_eq_false (fun hp => inactive hp.1)

private theorem same_coeff {k w : ℕ} (valid : k<A.circuit.gates.length)
    (skip : ¬A.mixed (wire (N:=N) k) ∨ w ∉ (gateAt A.circuit k).inputs) :
    A.coeff k w = A.coeff (k+1) w := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [A.coeff_step _ _ _ valid]
  rcases skip with no | no <;> simp [no]

private theorem or_coeff {k w : ℕ} (valid : k<A.circuit.gates.length)
    (mix : A.mixed (wire (N:=N) k)) (add : (gateAt A.circuit k).op=GateOp.or)
    (pos : 0<dL N A.circuit w) (mem : w ∈ (gateAt A.circuit k).inputs) :
    A.coeff k w = fun x => A.coeff (k+1) w x || A.coeff (k+1) (wire (N:=N) k) x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [A.coeff_step _ _ _ valid]
  have permitted : A.guard x k w := Or.inl add
  simp only [pos,mem,permitted,true_and,Bool.or_eq_true]
  tauto

private theorem and_coeff {k s u : ℕ} (valid : k<A.circuit.gates.length)
    (mix : A.mixed (wire (N:=N) k)) (pos : 0<dL N A.circuit u)
    (mem : u ∈ (gateAt A.circuit k).inputs)
    (gate : ∀ x, A.guard x k u ↔ E N A.circuit x (fun _ => false) s=true) :
    A.coeff k u = fun x => A.coeff (k+1) u x ||
        (A.coeff (k+1) (wire (N:=N) k) x && E N A.circuit x (fun _ => false) s) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [A.coeff_step _ _ _ valid]
  simp only [pos,mem,true_and,gate,Bool.or_eq_true,Bool.and_eq_true]
  tauto

abbrev Built (G : List Gate) (k : ℕ) := ∀ w, Good N G (A.coeff k w)
abbrev PureBuilt (G : List Gate) := ∀ w, w < N+N+A.circuit.gates.length →
  dL N A.circuit w=0 → Has N G (fun x => E N A.circuit x (fun _ => false) w)

theorem reverse_step (s : ℕ) (valid : s<A.circuit.gates.length) (G : List Gate)
    (wf : WFX N G) (baseW : A.PureBuilt G) (old : A.Built G (s+1)) :
    ∃ G', WFX N G' ∧ G'.length ≤ G.length + (if A.mixed (wire (N:=N) s) then 2 else 0) ∧
      (∀ f, Has N G f → Has N G' f) ∧ A.Built G' s := by
  classical
  by_cases mixed : A.mixed (wire (N:=N) s)
  swap
  · refine ⟨G,wf,by simp [mixed],fun _ h => h,fun w => ?_⟩
    rw [A.same_coeff valid (Or.inl mixed)]
    exact old w
  let g := wire (N:=N) s
  obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary s valid
  · obtain ⟨p,u,zero,pos,shape⟩ := A.and_operands valid mixed mul
    have ne : p≠u := fun eq => by rw [eq] at zero; omega
    have pu : p ∈ (gateAt A.circuit s).inputs ∧ u ∈ (gateAt A.circuit s).inputs := by
      rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mul]
    have wp := A.back s valid p pu.1
    let factor := fun x => E N A.circuit x (fun _ => false) p
    have pure : Has N G factor := baseW p (by omega) zero
    obtain ⟨G1,w1,l1,lift1,h1⟩ := good_and N G wf (A.coeff (s+1) g) factor (old g) pure
    obtain ⟨G2,w2,l2,lift2,h2⟩ := good_or N G1 w1 (A.coeff (s+1) u)
      (fun x => A.coeff (s+1) g x && factor x) (good_lift N _ _ _ lift1 (old u)) h1
    refine ⟨G2,w2,by rw [ifp mixed]; omega,fun f h => lift2 f (lift1 f h),fun w => ?_⟩
    by_cases enabled : 0<dL N A.circuit w
    swap
    · exact Or.inl (A.coeff_off enabled)
    by_cases wu : w=u
    · subst w
      rw [A.and_coeff valid mixed pos pu.2 (fun x => A.and_guard x mul ne shape)]
      exact h2
    · have no : w ∉ (gateAt A.circuit s).inputs := by
        intro mem
        have alt : w=p ∨ w=u := by
          rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · simpa [mul] using mem
          · simpa [mul,or_comm] using mem
        rcases alt with rfl | eq
        · omega
        · exact wu eq
      rw [A.same_coeff valid (Or.inr no)]
      exact good_lift N _ _ _ (fun f h => lift2 f (lift1 f h)) (old w)
  · obtain ⟨G1,w1,l1,lift1,h1⟩ := good_or N G wf (A.coeff (s+1) a) (A.coeff (s+1) g)
      (old a) (old g)
    obtain ⟨G2,w2,l2,lift2,h2⟩ := good_or N G1 w1 (A.coeff (s+1) b) (A.coeff (s+1) g)
      (good_lift N _ _ _ lift1 (old b)) (good_lift N _ _ _ lift1 (old g))
    refine ⟨G2,w2,by rw [ifp mixed]; omega,fun f h => lift2 f (lift1 f h),fun w => ?_⟩
    by_cases enabled : 0<dL N A.circuit w
    swap
    · exact Or.inl (A.coeff_off enabled)
    by_cases mem : w ∈ (gateAt A.circuit s).inputs
    · rw [A.or_coeff valid mixed (by simp [add]) enabled mem]
      simp only [add,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact good_lift N _ _ _ lift2 h1
      · exact h2
    · rw [A.same_coeff valid (Or.inr mem)]
      exact good_lift N _ _ _ (fun f h => lift2 f (lift1 f h)) (old w)

theorem compile (k : ℕ) (limit : k≤A.circuit.gates.length) :
    ∃ G, WFX N G ∧
      G.length + 2*cm N A.circuit k ≤ cx N A.circuit A.circuit.gates.length +
        2*cm N A.circuit A.circuit.gates.length ∧ A.PureBuilt G ∧ A.Built G k := by
  classical
  induction limit using Nat.decreasingInduction with
  | self =>
    obtain ⟨G,wf,sz,baseW⟩ := base N A.circuit A.binary A.back A.circuit.gates.length le_rfl
    refine ⟨G,wf,by omega,baseW,fun w => ?_⟩
    by_cases live : 0<dL N A.circuit w ∧ w=A.circuit.output
    · exact Or.inr (Or.inl (by funext x; exact decide_eq_true ⟨live.1,(A.final_path x _ _).mpr live.2⟩))
    · exact Or.inl (by funext x; exact decide_eq_false (fun h => live ⟨h.1,(A.final_path x _ _).mp h.2⟩))
  | of_succ k hk next =>
    obtain ⟨G,wf,sz,baseW,old⟩ := next
    obtain ⟨D,dwf,size,lift,wires⟩ := A.reverse_step k hk G wf baseW old
    refine ⟨D,dwf,?_,fun w hw hd => lift _ (baseW w hw hd),wires⟩
    rw [cm_succ] at sz
    by_cases mixed : A.mixed (wire (N:=N) k)
    · rw [ifp mixed] at size
      change _ + 2*(_ + if A.mixed (wire (N:=N) k) then 1 else 0) ≤ _ at sz
      rw [ifp mixed] at sz
      omega
    · rw [ifn mixed] at size
      change _ + 2*(_ + if A.mixed (wire (N:=N) k) then 1 else 0) ≤ _ at sz
      rw [ifn mixed] at sz
      omega

abbrev FullStep (x : Fin N → Bool) (u v : ℕ) : Prop :=
  ∃ j < A.circuit.gates.length, v=wire (N:=N) j ∧ A.mixed v ∧
    u ∈ (gateAt A.circuit j).inputs ∧ A.guard x j u

theorem full_path (x : Fin N → Bool) (h : ℕ) :
    A.Path 0 x h A.circuit.output ↔ Relation.ReflTransGen (A.FullStep x) h A.circuit.output := by
  have eq : A.Step 0 x = A.FullStep x := by
    funext u v
    apply propext
    exact ⟨fun ⟨j,hj,_,tail⟩ => ⟨j,hj,tail⟩,fun ⟨j,hj,tail⟩ => ⟨j,hj,Nat.zero_le _,tail⟩⟩
  unfold Path
  rw [eq]

theorem realize (out : A.mixed A.circuit.output) :
    ∃ (X : Circuit) (ph : ℕ → ℕ) (H : Set ℕ),
      ((∀ g ∈ X.gates, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length=2) ∧ ReadsBack N X) ∧
      X.size ≤ Set.ncard {j : ℕ | j<A.circuit.gates.length ∧ dL N A.circuit (wire (N:=N) j)=0} +
        2 * Set.ncard {j : ℕ | j<A.circuit.gates.length ∧ A.mixed (wire (N:=N) j)} ∧
      (∀ h ∈ H, Fr N A.circuit h) ∧
      (∀ h ∈ H, ∀ x, Relation.ReflTransGen (A.FullStep x) h A.circuit.output) ∧
      (∀ h, Fr N A.circuit h → h ∉ H → ∀ x : Fin N → Bool,
        ((X.wires (List.ofFn x)).getD (ph h) false=true ↔
          Relation.ReflTransGen (A.FullStep x) h A.circuit.output)) ∧
      ∀ x y, circuitFun (N+N) A.circuit (Fin.append x y)=true ↔
        circuitFun (N+N) A.circuit (Fin.append x (fun _ => false))=true ∨
        ∃ h, Fr N A.circuit h ∧ E N A.circuit (fun _ => false) y h=true ∧
          (h ∈ H ∨ (X.wires (List.ofFn x)).getD (ph h) false=true) := by
  classical
  obtain ⟨G,wf,size,_,built⟩ := A.compile 0 (Nat.zero_le _)
  let H : Set ℕ := {h | Fr N A.circuit h ∧ A.coeff 0 h=fun _ => true}
  let ph := phf N G (A.coeff 0)
  have key (h : ℕ) (fr : Fr N A.circuit h) (x : Fin N → Bool) :
      (h ∈ H ∨ XV N G x (ph h)=true) ↔ A.coeff 0 h x=true := by
    have spec := phf_spec N G (A.coeff 0) h x (built h)
    exact ⟨fun hp => hp.elim (fun z => spec.mp (Or.inl z.2)) (fun z => spec.mp (Or.inr z)),
      fun hp => (spec.mpr hp).elim (fun z => Or.inl ⟨fr,z⟩) Or.inr⟩
  have paths (h : ℕ) (fr : Fr N A.circuit h) (x : Fin N → Bool) :
      A.coeff 0 h x=true ↔ Relation.ReflTransGen (A.FullStep x) h A.circuit.output := by
    change decide (_ ∧ _) = true ↔ _
    rw [decide_eq_true_eq,A.full_path]
    exact ⟨And.right,fun path => ⟨fr.2.1,path⟩⟩
  refine ⟨⟨G,0⟩,ph,H,wf,?_,fun _ h => h.1,?_,?_,?_⟩
  · change G.length ≤ _+_
    rw [ncx N A.circuit,ncm N A.circuit]
    exact (Nat.le_add_right G.length _).trans size
  · intro h hh x
    exact (paths h hh.1 x).mp ((key h hh.1 x).mp (Or.inl hh))
  · intro h fr off x
    exact ⟨fun hx => (paths h fr x).mp ((key h fr x).mp (Or.inr hx)),
      fun hp => ((key h fr x).mpr ((paths h fr x).mpr hp)).resolve_left off⟩
  · intro x y
    change E N A.circuit x y A.circuit.output=true ↔ _
    rw [A.decomposition out]
    apply or_congr Iff.rfl
    exact ⟨fun ⟨h,fr,live,coef⟩ => ⟨h,fr,live,(key h fr x).mpr coef⟩,
      fun ⟨h,fr,live,hx⟩ => ⟨h,fr,live,(key h fr x).mp hx⟩⟩

end Network
end PEqualNP.Outside.L_meta_1943.Paths

theorem PEqualNP.Outside.L_meta_1943 :
∀ (N22 : ℕ) (C22 : PEqualNP.CircuitLowerBounds.Circuit), (∀ g22 ∈ C22.gates, (g22.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g22.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g22.inputs.length = 2) → PEqualNP.MetaComplexity.NestedCover.ReadsBack (N22 + N22) C22 → (∀ j22b < C22.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt C22 j22b).op = PEqualNP.CircuitLowerBounds.GateOp.and → (∃ i22 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 j22b).inputs, (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD i22 0 = 0) ∨ (∀ h22b ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 j22b).inputs, (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD h22b 0 = 0)) → 0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD C22.output 0 → 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD C22.output 0 → ∃ (X22 : PEqualNP.CircuitLowerBounds.Circuit) (ph22 : ℕ → ℕ) (H22 : Set ℕ), ((∀ g22a ∈ X22.gates, (g22a.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g22a.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g22a.inputs.length = 2) ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack N22 X22) ∧ X22.size ≤ Set.ncard {j22 : ℕ | j22 < C22.gates.length ∧ (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD (N22 + N22 + j22) 0 = 0} + 2 * Set.ncard {j22a : ℕ | j22a < C22.gates.length ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD (N22 + N22 + j22a) 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD (N22 + N22 + j22a) 0} ∧ (∀ h22 ∈ H22, ((C22.lineDegrees (N22 + N22) (Finset.range N22)).getD h22 0 = 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD h22 0 ∧ ∃ j22c < C22.gates.length, h22 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 j22c).inputs ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD (N22 + N22 + j22c) 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD (N22 + N22 + j22c) 0)) ∧ (∀ hv22 ∈ H22, ∀ xv22 : Fin N22 → Bool, (Relation.ReflTransGen (fun av22 bv22 : ℕ => ∃ jv22 < C22.gates.length, bv22 = N22 + N22 + jv22 ∧ (0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD bv22 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD bv22 0) ∧ av22 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22).inputs ∧ ((PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22).op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ ∀ iv22 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22).inputs, iv22 ≠ av22 → (C22.wires (List.ofFn (Fin.append xv22 (fun uv22 : Fin N22 => false)))).getD iv22 false = true)) hv22 C22.output)) ∧ (∀ hv22x1 : ℕ, ((C22.lineDegrees (N22 + N22) (Finset.range N22)).getD hv22x1 0 = 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD hv22x1 0 ∧ ∃ jv22x1 < C22.gates.length, hv22x1 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22x1).inputs ∧ (0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD (N22 + N22 + jv22x1) 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD (N22 + N22 + jv22x1) 0)) → hv22x1 ∉ H22 → ∀ xv22x1 : Fin N22 → Bool, ((X22.wires (List.ofFn xv22x1)).getD (ph22 hv22x1) false = true ↔ (Relation.ReflTransGen (fun av22x1 bv22x1 : ℕ => ∃ jv22x2 < C22.gates.length, bv22x1 = N22 + N22 + jv22x2 ∧ (0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD bv22x1 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD bv22x1 0) ∧ av22x1 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22x2).inputs ∧ ((PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22x2).op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ ∀ iv22x1 ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 jv22x2).inputs, iv22x1 ≠ av22x1 → (C22.wires (List.ofFn (Fin.append xv22x1 (fun uv22x1 : Fin N22 => false)))).getD iv22x1 false = true)) hv22x1 C22.output))) ∧ ∀ x22 y22 : Fin N22 → Bool, (PEqualNP.MetaComplexity.circuitFun (N22 + N22) C22 (Fin.append x22 y22) = true ↔ (PEqualNP.MetaComplexity.circuitFun (N22 + N22) C22 (Fin.append x22 (fun u22 : Fin N22 => false)) = true ∨ ∃ h22a : ℕ, ((C22.lineDegrees (N22 + N22) (Finset.range N22)).getD h22a 0 = 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD h22a 0 ∧ ∃ j22d < C22.gates.length, h22a ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C22 j22d).inputs ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.range N22)).getD (N22 + N22 + j22d) 0 ∧ 0 < (C22.lineDegrees (N22 + N22) (Finset.Ico N22 (N22 + N22))).getD (N22 + N22 + j22d) 0) ∧ (C22.wires (List.ofFn (Fin.append (fun u22a : Fin N22 => false) y22))).getD h22a false = true ∧ (h22a ∈ H22 ∨ (X22.wires (List.ofFn x22)).getD (ph22 h22a) false = true))) := by
  intro N C hg backward product op ol
  let A : PEqualNP.Outside.L_meta_1943.Paths.Network N := ⟨C,hg,backward,product⟩
  exact A.realize ⟨op,ol⟩
