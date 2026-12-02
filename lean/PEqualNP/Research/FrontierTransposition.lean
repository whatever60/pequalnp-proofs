import PEqualNP.Research.GateCost

/-!
# A sharper circuit for the path coefficients of L-meta-1943

At the first incoming contribution a reverse coefficient can use the new wire directly.
Count that first contribution by adding its endpoint to the set of pending wires. Each
processed mixed gate then costs at most one gate after the change in the size of this set.
-/

namespace PEqualNP.Outside.L_meta_1943.Paths.Network
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943.Base
open Finset WeightedCircuit
open scoped Classical

variable {N : ℕ} (A : Network N)

/-- Any coefficient absent from the pending set is zero whenever its wire is still
ahead of the reverse pass or is a terminal wire. -/
def Missing (k : ℕ) (S : Finset ℕ) :=
  ∀ w, (w<wire (N:=N) k ∨ ¬A.mixed w) → w ∉ S → A.coeff k w=fun _ => false

private theorem merge_budget (d : ℕ) (G : List Gate) (wf : WFX N G) (S : Finset ℕ) (w : ℕ)
    (f g : (Fin N → Bool) → Bool) (hf : Good N G f) (hg : Good N G g)
    (first : w ∉ S → f=fun _ => false) :
    ∃ D, WFX N D ∧ cost d D+(insert w S).card ≤ cost d G+S.card+1 ∧
      (∀ v, Has N G v → Has N D v) ∧ Good N D (fun x => f x || g x) := by
  classical
  by_cases hit : w ∈ S
  · obtain ⟨D,dwf,size,lift,new⟩ := combine_or d N G wf f g hf hg
    exact ⟨D,dwf,by rw [insert_eq_of_mem hit]; omega,lift,new⟩
  · have zero := first hit
    refine ⟨G,wf,by rw [card_insert_of_notMem hit]; omega,fun _ h => h,?_⟩
    simpa only [zero,Bool.false_or] using hg

private theorem smaller_eligible {k w : ℕ} (e : w<wire (N:=N) k ∨ ¬A.mixed w) :
    w<wire (N:=N) (k+1) ∨ ¬A.mixed w := by
  rcases e with lt | pure
  · exact Or.inl (by dsimp only [wire] at lt ⊢; omega)
  · exact Or.inr pure

private theorem skip_inactive {k : ℕ} (valid : k<A.circuit.gates.length)
    (zero : A.coeff (k+1) (wire (N:=N) k)=fun _ => false) (w : ℕ) :
    A.coeff k w = A.coeff (k+1) w := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [A.coeff_step _ _ _ valid,zero]
  simp only [Bool.false_eq_true,and_false,or_false]

private theorem child_zero {k w : ℕ} {S : Finset ℕ} (miss : A.Missing (k+1) S)
    (lt : w<wire (N:=N) k) (off : w ∉ S.erase (wire (N:=N) k)) :
    A.coeff (k+1) w = fun _ => false := by
  apply miss w (A.smaller_eligible (Or.inl lt))
  exact fun h => off (mem_erase.mpr ⟨Nat.ne_of_lt lt,h⟩)

private theorem missing_after {k w : ℕ} {S : Finset ℕ} (miss : A.Missing (k+1) S)
    (mix : A.mixed (wire (N:=N) k)) (e : w<wire (N:=N) k ∨ ¬A.mixed w)
    (off : w ∉ S.erase (wire (N:=N) k)) : A.coeff (k+1) w = fun _ => false := by
  have ne : w ≠ wire (N:=N) k := fun eq => by
    subst w
    rcases e with lt | pure
    · exact (Nat.lt_irrefl _ lt)
    · exact pure mix
  exact miss w (A.smaller_eligible e) (fun h => off (mem_erase.mpr ⟨ne,h⟩))

theorem sparse_step (d s : ℕ) (valid : s<A.circuit.gates.length) (G : List Gate) (S : Finset ℕ)
    (wf : WFX N G) (baseW : A.PureBuilt G) (old : A.Built G (s+1)) (miss : A.Missing (s+1) S) :
    ∃ D T, WFX N D ∧ cost d D+T.card ≤ cost d G+S.card+(if A.mixed (wire (N:=N) s) then price d (gateAt A.circuit s).op else 0) ∧
      (∀ f, Has N G f → Has N D f) ∧ A.Built D s ∧ A.Missing s T := by
  classical
  let g := wire (N:=N) s
  by_cases mixed : A.mixed g
  swap
  · refine ⟨G,S,wf,by rw [ifn mixed]; omega,fun _ h => h,fun w => ?_,fun w e off => ?_⟩
    · rw [A.same_coeff valid (Or.inl mixed)]
      exact old w
    · rw [A.same_coeff valid (Or.inl mixed)]
      exact miss w (A.smaller_eligible e) off
  by_cases used : g ∈ S
  swap
  · have zero := miss g (Or.inl (by dsimp only [g,wire]; omega)) used
    refine ⟨G,S,wf,by rw [ifp mixed]; omega,fun _ h => h,fun w => ?_,fun w e off => ?_⟩
    · rw [A.skip_inactive valid zero w]
      exact old w
    · rw [A.skip_inactive valid zero w]
      exact miss w (A.smaller_eligible e) off
  let B := S.erase g
  have release : B.card+1=S.card := card_erase_add_one used
  obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary s valid
  · obtain ⟨p,u,zero,pos,shape⟩ := A.and_operands valid mixed mul
    have ne : p≠u := fun eq => by rw [eq] at zero; omega
    have pu : p ∈ (gateAt A.circuit s).inputs ∧ u ∈ (gateAt A.circuit s).inputs := by
      rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mul]
    have wp := A.back s valid p pu.1
    have wu := A.back s valid u pu.2
    let factor := fun x => E N A.circuit x (fun _ => false) p
    have pure : Has N G factor := baseW p (by omega) zero
    obtain ⟨G1,w1,l1,lift1,h1⟩ := combine_and d N G wf (A.coeff (s+1) g) factor (old g) pure
    obtain ⟨G2,w2,l2,lift2,h2⟩ := merge_budget d G1 w1 B u (A.coeff (s+1) u)
      (fun x => A.coeff (s+1) g x && factor x) (good_lift N _ _ _ lift1 (old u)) h1 (A.child_zero miss wu)
    have excluded {w : ℕ} (live : 0<dL N A.circuit w) (neq : w ≠ u) :
        w ∉ (gateAt A.circuit s).inputs := by
      intro mem
      have alt : w=p ∨ w=u := by
        rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · simpa [mul] using mem
        · simpa [mul,or_comm] using mem
      rcases alt with rfl | eq
      · omega
      · exact neq eq
    refine ⟨G2,insert u B,w2,by rw [ifp mixed]; simp only [mul,price,reduceCtorEq,ite_false]; omega,fun f h => lift2 f (lift1 f h),?_,?_⟩
    · intro w
      by_cases live : 0<dL N A.circuit w
      swap
      · exact Or.inl (A.coeff_off live)
      by_cases eq : w=u
      · subst w
        rw [A.and_coeff valid mixed pos pu.2 (fun x => A.and_guard x mul ne shape)]
        exact h2
      · rw [A.same_coeff valid (Or.inr (excluded live eq))]
        exact good_lift N _ _ _ (fun f h => lift2 f (lift1 f h)) (old w)
    · intro w e off
      by_cases live : 0<dL N A.circuit w
      swap
      · exact A.coeff_off live
      rw [A.same_coeff valid (Or.inr (excluded live (fun eq => off (mem_insert.mpr (Or.inl eq)))))]
      exact A.missing_after miss mixed e (fun h => off (mem_insert_of_mem h))
  · have ab : a ∈ (gateAt A.circuit s).inputs ∧ b ∈ (gateAt A.circuit s).inputs := by simp [add]
    have la := A.back s valid a ab.1
    have lb := A.back s valid b ab.2
    obtain ⟨G1,w1,l1,lift1,h1⟩ := merge_budget d G wf B a (A.coeff (s+1) a) (A.coeff (s+1) g)
      (old a) (old g) (A.child_zero miss la)
    obtain ⟨G2,w2,l2,lift2,h2⟩ := merge_budget d G1 w1 (insert a B) b (A.coeff (s+1) b) (A.coeff (s+1) g)
      (good_lift N _ _ _ lift1 (old b)) (good_lift N _ _ _ lift1 (old g))
      (fun hb => A.child_zero miss lb (fun h => hb (mem_insert_of_mem h)))
    refine ⟨G2,insert b (insert a B),w2,by rw [ifp mixed]; simp only [add,price,ite_true]; omega,fun f h => lift2 f (lift1 f h),?_,?_⟩
    · intro w
      by_cases live : 0<dL N A.circuit w
      swap
      · exact Or.inl (A.coeff_off live)
      by_cases mem : w ∈ (gateAt A.circuit s).inputs
      · rw [A.or_coeff valid mixed (by simp [add]) live mem]
        simp only [add,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact good_lift N _ _ _ lift2 h1
        · exact h2
      · rw [A.same_coeff valid (Or.inr mem)]
        exact good_lift N _ _ _ (fun f h => lift2 f (lift1 f h)) (old w)
    · intro w e off
      have notmem : w ∉ (gateAt A.circuit s).inputs := by
        intro mem
        simp only [add,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> exact off (by simp)
      rw [A.same_coeff valid (Or.inr notmem)]
      exact A.missing_after miss mixed e (fun h => off (mem_insert_of_mem (mem_insert_of_mem h)))

theorem sparse_compile (d k : ℕ) (limit : k≤A.circuit.gates.length) :
    ∃ G S, WFX N G ∧ cost d G+S.card+mixedCost d N A.circuit k ≤
        pointCost d N A.circuit A.circuit.gates.length+mixedCost d N A.circuit A.circuit.gates.length+1 ∧
      A.PureBuilt G ∧ A.Built G k ∧ A.Missing k S := by
  classical
  induction limit using Nat.decreasingInduction with
  | self =>
    obtain ⟨G,wf,size,baseW⟩ := point_base d N A.circuit A.binary A.back A.circuit.gates.length le_rfl
    refine ⟨G,{A.circuit.output},wf,by rw [card_singleton]; omega,baseW,?_,?_⟩
    · intro w
      by_cases live : 0<dL N A.circuit w ∧ w=A.circuit.output
      · exact Or.inr (Or.inl (by funext x; exact decide_eq_true ⟨live.1,(A.final_path x _ _).mpr live.2⟩))
      · exact Or.inl (by funext x; exact decide_eq_false (fun h => live ⟨h.1,(A.final_path x _ _).mp h.2⟩))
    · intro w _ off
      funext x
      exact decide_eq_false (fun hp => off (mem_singleton.mpr ((A.final_path x _ _).mp hp.2)))
  | of_succ k valid next =>
    obtain ⟨G,S,wf,sz,baseW,old,miss⟩ := next
    obtain ⟨D,T,dwf,len,lift,built,missing⟩ := A.sparse_step d k valid G S wf baseW old miss
    refine ⟨D,T,dwf,?_,fun w hw hd => lift _ (baseW w hw hd),built,missing⟩
    rw [mixedCost_succ] at sz
    change _ + (_ + if A.mixed (wire (N:=N) k) then price d (gateAt A.circuit k).op else 0) ≤ _ at sz
    omega

/-- Frontier wires with a coefficient that is true on at least one assignment. -/
noncomputable def liveFrontiers : Finset ℕ := (range (N+N+A.circuit.gates.length)).filter
  (fun w => Fr N A.circuit w ∧ ∃ x, A.coeff 0 w x=true)

theorem weighted_frontier_budget (d : ℕ) :
    ∃ G, WFX N G ∧ cost d G+A.liveFrontiers.card ≤
      pointCost d N A.circuit A.circuit.gates.length+mixedCost d N A.circuit A.circuit.gates.length+1 ∧
      A.PureBuilt G ∧ A.Built G 0 := by
  obtain ⟨G,S,wf,budget,bases,built,missing⟩ := A.sparse_compile d 0 (Nat.zero_le _)
  have sub : A.liveFrontiers ⊆ S := by
    intro h hh
    obtain ⟨_,fr,x,on⟩ := mem_filter.mp hh
    have pure : ¬A.mixed h := fun mixed => (Nat.ne_of_gt mixed.1) fr.1
    by_contra absent
    rw [missing h (Or.inr pure) absent] at on
    contradiction
  have le := card_le_card sub
  exact ⟨G,wf,by omega,bases,built⟩


theorem frontier_budget :
    ∃ G, WFX N G ∧ G.length+A.liveFrontiers.card ≤
      cx N A.circuit A.circuit.gates.length+cm N A.circuit A.circuit.gates.length+1 ∧
      A.PureBuilt G ∧ A.Built G 0 := by
  simpa only [cost_one,pointCost_one,mixedCost_one] using A.weighted_frontier_budget 1

theorem frontier_or_budget :
    ∃ G, WFX N G ∧ (G.filter (fun h => h.op=GateOp.or)).length+A.liveFrontiers.card ≤
      pointCost 0 N A.circuit A.circuit.gates.length+mixedCost 0 N A.circuit A.circuit.gates.length+1 ∧
      A.PureBuilt G ∧ A.Built G 0 := by
  simpa only [cost_zero] using A.weighted_frontier_budget 0

end PEqualNP.Outside.L_meta_1943.Paths.Network
