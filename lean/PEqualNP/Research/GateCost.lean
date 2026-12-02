import PEqualNP.Outside.L_meta_1943

/-!
# Costs with unit weight for OR and a parameter for AND

Weights zero and one give separate bounds on the OR count and the total size of
the same reverse construction. The elementary gate assembly uses the evaluation
lemmas of the exact L-meta-1943 proof.
-/

namespace WeightedCircuit
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943.Base
open Finset
open scoped Classical

noncomputable def price (d : ℕ) (op : GateOp) : ℕ := if op=GateOp.or then 1 else d

noncomputable def cost (d : ℕ) (G : List Gate) := (G.map (fun h => price d h.op)).sum

@[simp] theorem cost_one (G : List Gate) : cost 1 G = G.length := by
  induction G with
  | nil => rfl
  | cons h G ih =>
    change price 1 h.op + cost 1 G = G.length+1
    simp only [price,ite_self,ih]; omega

theorem cost_zero (G : List Gate) :
    cost 0 G = (G.filter (fun h => h.op=GateOp.or)).length := by
  induction G with
  | nil => rfl
  | cons h G ih =>
    change price 0 h.op + cost 0 G = _
    by_cases ho : h.op=GateOp.or <;> simp [price,ho,ih,Nat.add_comm]

noncomputable def pointCost (d N : ℕ) (C : Circuit) (k : ℕ) :=
  ∑ j ∈ range k, if dL N C (N+N+j)=0 then price d (gateAt C j).op else 0

noncomputable def mixedCost (d N : ℕ) (C : Circuit) (k : ℕ) :=
  ∑ j ∈ range k, if 0<dP N C (N+N+j) ∧ 0<dL N C (N+N+j) then price d (gateAt C j).op else 0

theorem pointCost_succ (d N : ℕ) (C : Circuit) (k : ℕ) :
    pointCost d N C (k+1) = pointCost d N C k + if dL N C (N+N+k)=0 then price d (gateAt C k).op else 0 :=
  sum_range_succ ..

theorem mixedCost_succ (d N : ℕ) (C : Circuit) (k : ℕ) :
    mixedCost d N C (k+1) = mixedCost d N C k +
       if 0<dP N C (N+N+k) ∧ 0<dL N C (N+N+k) then price d (gateAt C k).op else 0 := sum_range_succ ..

@[simp] theorem pointCost_one (N : ℕ) (C : Circuit) (k : ℕ) : pointCost 1 N C k = cx N C k := by
  simp only [pointCost,cx,price,ite_self]

@[simp] theorem mixedCost_one (N : ℕ) (C : Circuit) (k : ℕ) : mixedCost 1 N C k = cm N C k := by
  simp only [mixedCost,cm,price,ite_self]

theorem add_op (d N : ℕ) (G : List Gate) (hW : WFX N G) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (f g : (Fin N → Bool) → Bool)
    (hf : Has N G f) (hg : Has N G g) :
    ∃ G', WFX N G' ∧ cost d G' = cost d G + price d op ∧ (∀ h, Has N G h → Has N G' h) ∧
      Has N G' (fun x => op.eval [f x, g x]) := by
  obtain ⟨i, hi, hfi⟩ := hf
  obtain ⟨j, hj, hgj⟩ := hg
  refine ⟨G ++ [⟨op, [i, j]⟩], ⟨?_, ?_⟩, by simp [cost], ?_, ?_⟩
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

theorem add_and (d N : ℕ) (G : List Gate) (hW : WFX N G) (f g : (Fin N → Bool) → Bool)
    (hf : Has N G f) (hg : Has N G g) :
    ∃ G', WFX N G' ∧ cost d G' = cost d G + d ∧ (∀ h, Has N G h → Has N G' h) ∧
      Has N G' (fun x => f x && g x) := by
  obtain ⟨G', h1, h2, h3, h4⟩ := add_op d N G hW GateOp.and (Or.inl rfl) f g hf hg
  refine ⟨G', h1, by simpa [price] using h2, h3, ?_⟩
  have e : (fun x => GateOp.and.eval [f x, g x]) = (fun x => f x && g x) := by
    funext x
    simp [GateOp.eval]
  rw [← e]
  exact h4

theorem add_or (d N : ℕ) (G : List Gate) (hW : WFX N G) (f g : (Fin N → Bool) → Bool)
    (hf : Has N G f) (hg : Has N G g) :
    ∃ G', WFX N G' ∧ cost d G' = cost d G + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
      Has N G' (fun x => f x || g x) := by
  obtain ⟨G', h1, h2, h3, h4⟩ := add_op d N G hW GateOp.or (Or.inr rfl) f g hf hg
  refine ⟨G', h1, by simpa [price] using h2, h3, ?_⟩
  have e : (fun x => GateOp.or.eval [f x, g x]) = (fun x => f x || g x) := by
    funext x
    simp [GateOp.eval]
  rw [← e]
  exact h4

theorem combine_or (d N : ℕ) (G : List Gate) (hW : WFX N G) (f g : (Fin N → Bool) → Bool)
    (hf : Good N G f) (hg : Good N G g) :
    ∃ G', WFX N G' ∧ cost d G' ≤ cost d G + 1 ∧ (∀ h, Has N G h → Has N G' h) ∧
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
    · obtain ⟨G', h1, h2, h3, h4⟩ := add_or d N G hW f g hf hg
      exact ⟨G', h1, by omega, h3, Or.inr (Or.inr h4)⟩

theorem combine_and (d N : ℕ) (G : List Gate) (hW : WFX N G) (f s : (Fin N → Bool) → Bool)
    (hf : Good N G f) (hs : Has N G s) :
    ∃ G', WFX N G' ∧ cost d G' ≤ cost d G + d ∧ (∀ h, Has N G h → Has N G' h) ∧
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
  · obtain ⟨G', h1, h2, h3, h4⟩ := add_and d N G hW f s hf hs
    exact ⟨G', h1, by omega, h3, Or.inr (Or.inr h4)⟩

theorem point_base (d N : ℕ) (C : Circuit)
    (hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hrb : ReadsBack (N + N) C) :
    ∀ k, k ≤ C.gates.length → ∃ G, WFX N G ∧ cost d G ≤ pointCost d N C k ∧
      ∀ w, w < N + N + k → dL N C w = 0 → Has N G (fun x => E N C x (fun _ => false) w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], ⟨by simp, ?_⟩, by simp [cost,pointCost], ?_⟩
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
        obtain ⟨G', h1, h2, h3, h4⟩ := add_and d N G hW _ _ (hhas a ha (by omega))
          (hhas b hb (by omega))
        refine ⟨G', h1, ?_, ?_⟩
        · rw [pointCost_succ, ifp hd0,hab]
          simp only [price,reduceCtorEq,ite_false]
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
        obtain ⟨G', h1, h2, h3, h4⟩ := add_or d N G hW _ _ (hhas a ha (by omega))
          (hhas b hb (by omega))
        refine ⟨G', h1, ?_, ?_⟩
        · rw [pointCost_succ, ifp hd0,hab]
          simp only [price,ite_true]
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
      · rw [pointCost_succ, ifn hd0]
        omega
      · intro w hw hd
        have hwk : w ≠ N + N + k := by
          intro hc
          rw [hc] at hd
          exact hd0 hd
        exact hhas w (by omega) hd

end WeightedCircuit
