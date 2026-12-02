import PEqualNP.Research.InnerAndBound

/-! # Restricting the true anchors to a hereditary family

The anchors must be independent in the graph. They may additionally obey any
hereditary constraint containing all singletons. Inputs that cannot be added to
the current anchors are fixed false. This extra freedom is useful for incidence
geometries, where it prevents too many anchors from entering one line or pencil.
-/

namespace InnerAndRestriction
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open EdgeOwnership CleanedNonEdge Finset
open scoped Classical

structure System {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  allow : Finset V → Prop
  empty : allow ∅
  single : ∀ v, allow {v}
  down : ∀ {A B}, A ⊆ B → allow B → allow A
  independent : ∀ A, allow A → Independent G A

namespace System
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (F : System G)

def available (A : Finset V) (v : V) := v∉A ∧ F.allow (insert v A)

def Blocked (A : Finset V) (v : V) := v∉A ∧ ¬ F.allow (insert v A)

/-- Each forbidden input is joined to the anchors so that an ordinary independent
set restriction realizes exactly the current hereditary constraint. -/
def augmented (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ u∈A ∧ F.Blocked A v ∨ v∈A ∧ F.Blocked A u
  symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun d => Or.inr d.symm)⟩
  loopless := ⟨fun u e => e.elim (fun d => d.ne rfl) (fun h => h.elim (fun t => t.2.1 t.1) (fun t => t.2.1 t.1))⟩

theorem augmented_independent {A : Finset V} (valid : F.allow A) : Independent (F.augmented A) A := by
  intro u hu v hv e
  exact e.elim (F.independent _ valid u hu v hv) (fun d => d.elim (fun h => h.2.1 hv) (fun h => h.2.1 hu))

theorem compatible_iff {A : Finset V} (valid : F.allow A) (x : Input V) :
    Compatible (F.augmented A) A x ↔ (∀ a∈A, x a=true) ∧ ∀ v, ¬F.allow (insert v A) → x v=false := by
  constructor
  · rintro ⟨ons,offs⟩
    refine ⟨ons,fun v bad => ?_⟩
    have outside : v∉A := fun hv => bad ((insert_eq_of_mem hv).symm ▸ valid)
    rcases A.eq_empty_or_nonempty with empty | ⟨a,ha⟩
    · exact (bad (by simpa [empty] using F.single v)).elim
    · exact offs a ha v (Or.inr (Or.inl ⟨ha,outside,bad⟩))
  · rintro ⟨ons,offs⟩
    refine ⟨ons,fun a ha v edge => ?_⟩
    rcases edge with original | blocked | reverse
    · exact offs v (fun ok => F.independent _ ok a (mem_insert_of_mem ha) v (mem_insert_self ..) original)
    · exact offs v blocked.2.2
    · exact (reverse.2.1 ha).elim

theorem free_iff {A : Finset V} (valid : F.allow A) (v : V) :
    Free (F.augmented A) A v ↔ F.available A v := by
  constructor
  · rintro ⟨outside,no⟩
    refine ⟨outside,?_⟩
    by_contra bad
    rcases A.eq_empty_or_nonempty with empty | ⟨a,ha⟩
    · exact bad (by simpa [empty] using F.single v)
    · exact no a ha (Or.inr (Or.inl ⟨ha,outside,bad⟩))
  · rintro ⟨outside,ok⟩
    refine ⟨outside,fun a ha e => ?_⟩
    rcases e with edge | bad | reverse
    · exact F.independent _ ok a (mem_insert_of_mem ha) v (mem_insert_self ..) edge
    · exact bad.2.2 ok
    · exact reverse.2.1 ha

theorem extend_inputs {A B : Finset V} (inc : A ⊆ B) (vb : F.allow B) {x : Input V}
    (hx : Compatible (F.augmented B) B x) : Compatible (F.augmented A) A x := by
  obtain ⟨ons,offs⟩ := (F.compatible_iff vb x).mp hx
  exact (F.compatible_iff (F.down inc vb) x).mpr
    ⟨fun a ha => ons a (inc ha),fun v bad => offs v (fun ok => bad (F.down (insert_subset_insert v inc) ok))⟩

theorem extend_linear {A B : Finset V} (inc : A ⊆ B) (vb : F.allow B) {f : Input V → Bool}
    (old : Linear (F.augmented A) A f) : Linear (F.augmented B) B f := by
  rcases old with top | ⟨S,eval⟩
  · exact Or.inl fun x hx => top x (F.extend_inputs inc vb hx)
  · exact Or.inr ⟨S,fun x hx => eval x (F.extend_inputs inc vb hx)⟩

theorem freeze {A : Finset V} {f : Input V → Bool} (valid : F.allow A) (lin : Linear (F.augmented A) A f) :
    ∃ B : Finset V, A ⊆ B ∧ F.allow B ∧ B.card≤A.card+1 ∧
      ∃ d : Bool, ∀ x, Compatible (F.augmented B) B x → f x=d := by
  classical
  rcases lin with top | ⟨S,val⟩
  · exact ⟨A,Subset.rfl,valid,by omega,true,top⟩
  by_cases live : ∃ v∈S, F.allow (insert v A)
  · obtain ⟨v,vs,vok⟩ := live
    exact ⟨insert v A,subset_insert ..,vok,card_insert_le ..,true,fun x hx =>
      (val x (F.extend_inputs (subset_insert ..) vok hx)).mpr ⟨v,vs,hx.1 v (mem_insert_self ..)⟩⟩
  · refine ⟨A,Subset.rfl,valid,by omega,false,fun x hx => Bool.eq_false_iff.mpr ?_⟩
    intro on
    obtain ⟨v,vs,vx⟩ := (val x hx).mp on
    have off := ((F.compatible_iff valid x).mp hx).2 v (fun ok => live ⟨v,vs,ok⟩)
    exact Bool.noConfusion (vx.symm.trans off)

def remainder (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ F.available A u ∧ F.available A v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem remainder_eq {A : Finset V} (valid : F.allow A) : residual (F.augmented A) A=F.remainder A := by
  ext u v
  change ((F.augmented A).Adj u v ∧ Free (F.augmented A) A u ∧ Free (F.augmented A) A v) ↔ _
  rw [F.free_iff valid u,F.free_iff valid v]
  constructor
  · rintro ⟨e,au,av⟩
    rcases e with edge | left | right
    · exact ⟨edge,au,av⟩
    · exact (au.1 left.1).elim
    · exact (av.1 right.1).elim
  · rintro ⟨e,au,av⟩
    exact ⟨Or.inl e,au,av⟩

end System

namespace System
variable {n : ℕ} {G : SimpleGraph (Fin n)} (F : System G) {C : Circuit}

private theorem operand (ao : IsAO2 n C) {A : Finset (Fin n)} {k : ℕ} (hk : k<C.gates.length) (b : Fin 2)
    (used : Inner n C k ∨ (gateAt C k).op=GateOp.and)
    (past : ∀ i<k, Inner n C i → Linear (F.augmented A) A (gateVal n C i)) :
    Linear (F.augmented A) A (wireVal n C (opnd C k b)) := by
  let w := opnd C k b
  by_cases input : w < n
  · exact (Linear.var (F.augmented A) A ⟨w,input⟩).congr _ fun x _ => (FoldProg.wireVal_lt C w input x).symm
  · let i := w-n
    have read : opnd C k b=n+i := by dsimp [i]; change w=_; omega
    have lt := LeafBound.opnd_lt ao hk b
    have val := past i (by omega) (parent_inner ao hk b read used)
    rw [read]; exact val

private theorem prefix_reduction (ao : IsAO2 n C) (s : ℕ) (valid : s≤C.gates.length) :
    ∃ A : Finset (Fin n), F.allow A ∧ A.card≤(innerAnds n C s).card ∧
      (∀ i<s, Inner n C i → Linear (F.augmented A) A (gateVal n C i)) ∧
      ∀ i<s, Inner n C i → (gateAt C i).op=GateOp.and →
        ∃ b : Bool, ∀ x, Compatible (F.augmented A) A x → wireVal n C (opnd C i 0) x=b := by
  classical
  induction s with
  | zero => exact ⟨∅,F.empty,by simp,by simp,by simp⟩
  | succ s ih =>
    have hs : s<C.gates.length := by omega
    obtain ⟨A,ok,cap,past,frozen⟩ := ih (by omega)
    have next : innerAnds n C (s+1) = if Inner n C s ∧ (gateAt C s).op=GateOp.and
        then insert s (innerAnds n C s) else innerAnds n C s := by
      unfold innerAnds; rw [range_add_one,filter_insert]
    by_cases use : Inner n C s
    · have vals := fun b => F.operand ao hs b (Or.inl use) past
      rcases LeafBound.ao_op ao hs with mul | add
      · obtain ⟨B,inc,vb,size,d,ev⟩ := F.freeze ok (vals 0)
        have fresh : s∉innerAnds n C s := by simp [innerAnds]
        refine ⟨B,vb,?_,?_,?_⟩
        · rw [next,ite_eq_left ⟨use,mul⟩,card_insert_of_notMem fresh]; omega
        · intro i hi used
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
          · exact F.extend_linear inc vb (past _ earlier used)
          · refine ((F.extend_linear inc vb (vals 1)).conj_const _ d ev).congr _ fun x _ => ?_
            rw [FoldProg.gate_eq C ao _ hs x]; simp [mul,FoldProg.isA,FoldProg.opv]
        · intro i hi used andGate
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
          · obtain ⟨bit,se⟩ := frozen _ earlier used andGate
            exact ⟨bit,fun x hx => se x (F.extend_inputs inc vb hx)⟩
          · exact ⟨d,ev⟩
      · refine ⟨A,ok,by simpa [next,add] using cap,?_,?_⟩
        · intro i hi used
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
          · exact past _ earlier used
          · exact ((vals 0).disj _ (vals 1)).congr _ fun x _ => by
              rw [FoldProg.gate_eq C ao _ hs x]; simp [add,FoldProg.isA,FoldProg.opv]
        · intro i hi used andGate
          have ne : i≠s := fun eq => GateOp.noConfusion (add.symm.trans (eq ▸ andGate))
          exact frozen _ (by omega) used andGate
    · refine ⟨A,ok,by simpa [next,use] using cap,?_,?_⟩
      · intro i hi used
        exact past _ (by by_contra bad; exact use ((by omega : i=s) ▸ used)) used
      · intro i hi used andGate
        exact frozen _ (by by_contra bad; exact use ((by omega : i=s) ▸ used)) used andGate

theorem edge_budget [DecidableRel G.Adj] (C : Circuit) (ao : IsAO2 n C)
    (computes : circuitFun n C=graphFun G ∅) (four : NoFourCycle G) :
    ∃ A : Finset (Fin n), F.allow A ∧ A.card≤(innerAnds n C C.gates.length).card ∧
      (F.remainder A).edgeFinset.card+(innerAnds n C C.gates.length).card≤C.size := by
  classical
  obtain ⟨A,va,cap,_,frozen⟩ := F.prefix_reduction ao _ le_rfl
  let R : Restricted n := ⟨F.augmented A,C,A,ao,F.augmented_independent va,frozen⟩
  have co : R.CorrectOnRestriction := by
    intro x hx
    rw [show circuitFun n R.circuit x=graphFun G ∅ x from congrFun computes x]
    apply Bool.eq_iff_iff.mpr
    rw [FoldProg.graphFun_empty,FoldProg.graphFun_empty]
    constructor
    · rintro ⟨u,v,edge,pu,pv⟩
      exact ⟨u,v,Or.inl edge,pu,pv⟩
    · rintro ⟨u,v,edge,pu,pv⟩
      rcases edge with good | bad | rev
      · exact ⟨u,v,good,pu,pv⟩
      · exact Bool.noConfusion (pv.symm.trans (((F.compatible_iff va x).mp hx).2 v bad.2.2))
      · exact Bool.noConfusion (pu.symm.trans (((F.compatible_iff va x).mp hx).2 u rev.2.2))
  have rem4 : NoFourCycle (F.remainder A) := by
    intro u v ne
    refine (card_le_card ?_).trans (four u v ne)
    intro w hw
    obtain ⟨_,uw,vw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,uw.1,vw.1⟩
  have fourR : NoFourCycle (residual R.graph R.anchors) := by
    change NoFourCycle (residual (F.augmented A) A)
    rw [F.remainder_eq va]; exact rem4
  have bound := (R.residual_counts_on co fourR).1
  change (residual (F.augmented A) A).edgeFinset.card+_≤_ at bound
  rw [F.remainder_eq va] at bound
  exact ⟨A,va,cap,bound⟩

end System
end InnerAndRestriction
