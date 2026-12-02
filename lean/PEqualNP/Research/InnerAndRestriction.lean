import PEqualNP.MetaComplexity.Helpers.FoldCircuit
import PEqualNP.MetaComplexity.Helpers.A5387

/-!
# Eliminating inner AND gates by fixing an independent set

An anchor set is held true and all its neighbors false. The graph edge
function on the remaining vertices is precisely the residual edge function.
One new anchor suffices to make any disjunction of variables constant. Working
from inputs to output gives a common restriction on which every inner AND has
a constant operand. Gate indices and values use the OpenGoat circuit model.
-/

namespace InnerAndRestriction
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open CleanedNonEdge EdgeOwnership Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)
abbrev Input (V : Type*) := V → Bool

def Independent (I : Finset V) : Prop := ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v

/-- Precisely the inputs keeping the anchors on and all their neighbors off. -/
def Compatible (I : Finset V) (x : Input V) : Prop :=
  (∀ u ∈ I, x u = true) ∧ ∀ u ∈ I, ∀ v, G.Adj u v → x v = false

theorem Compatible.mono {I J : Finset V} {x : Input V} (h : Compatible G J x)
    (inc : I ⊆ J) : Compatible G I x :=
  ⟨fun u hu => h.1 u (inc hu), fun u hu => h.2 u (inc hu)⟩

/-- A wire is a constant one or a positive disjunction on the restricted inputs. -/
def Linear (I : Finset V) (f : Input V → Bool) : Prop :=
  (∀ x, Compatible G I x → f x = true) ∨
  ∃ S : Finset V, ∀ x, Compatible G I x → (f x = true ↔ ∃ u ∈ S, x u = true)

theorem Linear.mono {I J : Finset V} {f : Input V → Bool} (h : Linear G I f) (inc : I ⊆ J) :
    Linear G J f := by
  rcases h with top | ⟨S,eval⟩
  · exact Or.inl fun x hx => top x (hx.mono G inc)
  · exact Or.inr ⟨S,fun x hx => eval x (hx.mono G inc)⟩

theorem Linear.var (I : Finset V) (u : V) : Linear G I (fun x => x u) :=
  Or.inr ⟨{u},by simp⟩

theorem Linear.congr {I : Finset V} {f g : Input V → Bool} (h : Linear G I f)
    (eq : ∀ x, Compatible G I x → f x = g x) : Linear G I g := by
  rcases h with top | ⟨S,eval⟩
  · exact Or.inl fun x hx => (eq x hx).symm.trans (top x hx)
  · exact Or.inr ⟨S,fun x hx => by rw [← eq x hx]; exact eval x hx⟩

theorem Linear.disj {I : Finset V} {f g : Input V → Bool} (hf : Linear G I f) (hg : Linear G I g) :
    Linear G I (fun x => f x || g x) := by
  rcases hf with top | ⟨S,hs⟩
  · exact Or.inl fun x hx => by simp [top x hx]
  rcases hg with top | ⟨T,ht⟩
  · exact Or.inl fun x hx => by simp [top x hx]
  refine Or.inr ⟨S ∪ T,fun x hx => ?_⟩
  simp only [Bool.or_eq_true, hs x hx, ht x hx, mem_union]
  aesop

theorem Linear.freeze {I : Finset V} {f : Input V → Bool} (hi : Independent G I)
    (hf : Linear G I f) :
    ∃ J : Finset V, I ⊆ J ∧ Independent G J ∧ J.card ≤ I.card+1 ∧
      ∃ b : Bool, ∀ x, Compatible G J x → f x = b := by
  classical
  rcases hf with top | ⟨S,eval⟩
  · exact ⟨I,Subset.rfl,hi,by omega,true,top⟩
  by_cases free : ∃ v ∈ S, ∀ u ∈ I, ¬ G.Adj u v
  · obtain ⟨v,vs,safe⟩ := free
    have inc : I ⊆ insert v I := subset_insert _ _
    have indep : Independent G (insert v I) := by
      intro a ha b hb
      rcases mem_insert.mp ha with eq | ain
      · subst a
        rcases mem_insert.mp hb with eq | bin
        · subst b; exact G.loopless.irrefl _
        · exact fun e => safe _ bin e.symm
      · rcases mem_insert.mp hb with eq | bin
        · subst b; exact safe _ ain
        · exact hi _ ain _ bin
    exact ⟨insert v I,inc,indep,card_insert_le _ _,true,fun x hx =>
      (eval x (hx.mono G inc)).mpr ⟨v,vs,hx.1 v (mem_insert_self ..)⟩⟩
  · refine ⟨I,Subset.rfl,hi,by omega,false,fun x hx => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨v,vs,xv⟩ := (eval x hx).mp on
    exact free ⟨v,vs,fun u ui e => Bool.noConfusion (xv.symm.trans (hx.2 u ui v e))⟩

theorem Linear.conj_const {I : Finset V} {f g : Input V → Bool} (hg : Linear G I g)
    (b : Bool) (frozen : ∀ x, Compatible G I x → f x=b) :
    Linear G I (fun x => f x && g x) := by
  cases b with
  | false =>
    exact Or.inr ⟨∅,fun x hx => by simp [frozen x hx]⟩
  | true =>
    exact hg.congr G fun x hx => by simp [frozen x hx]


section Circuit
variable {n : ℕ} {C : Circuit}

def Inner (n : ℕ) (C : Circuit) (k : ℕ) : Prop :=
  ∃ a < C.gates.length, (gateAt C a).op = GateOp.and ∧ InCone n C k a

open scoped Classical in
noncomputable def innerAnds (n : ℕ) (C : Circuit) (s : ℕ) :=
  (range s).filter fun k => Inner n C k ∧ (gateAt C k).op = GateOp.and

private theorem parent_inner (ao : IsAO2 n C) {k : ℕ} (hk : k < C.gates.length) (b : Fin 2)
    {i : ℕ} (read : opnd C k b = n+i) (used : Inner n C k ∨ (gateAt C k).op = GateOp.and) :
    Inner n C i := by
  have step := LeafBound.step_opnd ao hk b
  rw [read] at step
  have inside := (LeafBound.inCone_iff_trans n C ao.2.1 i k hk).2 (.single step)
  rcases used with ⟨a,ha,op,above⟩ | op
  · exact ⟨a,ha,op,Helpers.A5387.cone_trans ao ha hk inside above⟩
  · exact ⟨k,hk,op,inside⟩

private def Frozen (H : SimpleGraph (Fin n)) (I : Finset (Fin n)) (k : ℕ) (D : Circuit) : Prop :=
  ∃ b : Bool, ∀ x, Compatible H I x → wireVal n D (opnd D k 0) x = b

private theorem operand_linear (H : SimpleGraph (Fin n)) (ao : IsAO2 n C)
    {I : Finset (Fin n)} {k : ℕ} (hk : k < C.gates.length) (b : Fin 2)
    (used : Inner n C k ∨ (gateAt C k).op = GateOp.and)
    (past : ∀ i < k, Inner n C i → Linear H I (gateVal n C i)) :
    Linear H I (wireVal n C (opnd C k b)) := by
  let w := opnd C k b
  by_cases input : w < n
  · exact (Linear.var H I ⟨w,input⟩).congr H fun x _ => (FoldProg.wireVal_lt C w input x).symm
  · let i := w-n
    have read : opnd C k b = n+i := by dsimp [i]; change w = _; omega
    have lt := LeafBound.opnd_lt ao hk b
    have value := past i (by omega) (parent_inner ao hk b read used)
    rw [read]
    exact value

private theorem prefix_restriction (H : SimpleGraph (Fin n)) (ao : IsAO2 n C) (s : ℕ)
    (valid : s ≤ C.gates.length) :
    ∃ I : Finset (Fin n), Independent H I ∧ I.card ≤ (innerAnds n C s).card ∧
      (∀ i < s, Inner n C i → Linear H I (gateVal n C i)) ∧
      ∀ i < s, Inner n C i → (gateAt C i).op = GateOp.and → Frozen H I i C := by
  classical
  induction s with
  | zero =>
    exact ⟨∅,by simp [Independent],by simp,by simp,by simp⟩
  | succ s ih =>
    have hs : s < C.gates.length := by omega
    obtain ⟨I,ind,bound,past,frozen⟩ := ih (by omega)
    have next : innerAnds n C (s+1) = if Inner n C s ∧ (gateAt C s).op = GateOp.and
        then insert s (innerAnds n C s) else innerAnds n C s := by
      unfold innerAnds
      rw [range_add_one,filter_insert]
    by_cases use : Inner n C s
    · have vals := fun b => operand_linear H ao hs b (Or.inl use) past
      rcases LeafBound.ao_op ao hs with hAnd | hOr
      · obtain ⟨J,inc,ji,sz,d,dval⟩ := (vals 0).freeze H ind
        have fresh : s ∉ innerAnds n C s := by simp [innerAnds]
        refine ⟨J,ji,?_,?_,?_⟩
        · rw [next,ite_eq_left ⟨use,hAnd⟩,card_insert_of_notMem fresh]
          omega
        · intro i hi used
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
          · exact (past _ earlier used).mono H inc
          · refine (((vals 1).mono H inc).conj_const H d dval).congr H fun x _ => ?_
            rw [FoldProg.gate_eq C ao _ hs x]
            simp [hAnd,FoldProg.isA,FoldProg.opv]
        · intro i hi used andGate
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
          · obtain ⟨d,ev⟩ := frozen _ earlier used andGate
            exact ⟨d,fun x hx => ev x (hx.mono H inc)⟩
          · exact ⟨d,dval⟩
      · refine ⟨I,ind,by simpa [next,hOr] using bound,?_,?_⟩
        · intro i hi used
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
          · exact past _ earlier used
          · refine ((vals 0).disj H (vals 1)).congr H fun x _ => ?_
            rw [FoldProg.gate_eq C ao _ hs x]
            simp [hOr,FoldProg.isA,FoldProg.opv]
        · intro i hi used andGate
          have ne : i ≠ s := by
            intro eq
            have clash : GateOp.or = GateOp.and := hOr.symm.trans (eq ▸ andGate)
            cases clash
          exact frozen _ (by omega) used andGate
    · refine ⟨I,ind,by simpa [next,use] using bound,?_,?_⟩
      · intro i hi used
        exact past _ (by by_contra bad; exact use ((by omega : i=s) ▸ used)) used
      · intro i hi used
        exact frozen _ (by by_contra bad; exact use ((by omega : i=s) ▸ used)) used

/-- An independent set of at most one vertex per inner AND simultaneously turns
one operand of each such gate into a constant. No optimality assumption is needed. -/
theorem restrict_inner (H : SimpleGraph (Fin n)) (ao : IsAO2 n C) :
    ∃ I : Finset (Fin n), Independent H I ∧ I.card ≤ (innerAnds n C C.gates.length).card ∧
      (∀ i < C.gates.length, Inner n C i → (gateAt C i).op = GateOp.and →
        ∃ b : Bool, ∀ x, Compatible H I x → wireVal n C (opnd C i 0) x = b) ∧
      ∀ i < C.gates.length, (gateAt C i).op = GateOp.and → ∀ b : Fin 2,
        Linear H I (wireVal n C (opnd C i b)) := by
  obtain ⟨I,ind,sz,linear,frozen⟩ := prefix_restriction H ao C.gates.length le_rfl
  refine ⟨I,ind,sz,frozen,fun i hi hAnd b => operand_linear H ao hi b (Or.inr hAnd) ?_⟩
  exact fun j hj => linear j (hj.trans hi)

/-- The number of inner ANDs is bounded by the desk's dirty-gate count in top form. -/
theorem inner_subset_junk (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (normal : TopForm H C) :
    innerAnds n C C.gates.length ⊆ junk H C := by
  classical
  intro i hi
  obtain ⟨range,⟨a,ha,op,inside⟩,andOp⟩ := mem_filter.mp hi
  have ilt := mem_range.mp range
  refine mem_filter.mpr ⟨range,andOp,ilt,?_⟩
  by_contra none
  push Not at none
  exact normal i ilt a ha andOp (fun x on => by simpa using none x on) op inside

end Circuit
end InnerAndRestriction
