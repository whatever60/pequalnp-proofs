import PEqualNP.Research.RestrictedWires
import PEqualNP.Research.WireCounting

/-!
# Counting the OR gates combining surviving products

Each outer product introduces one new label. Every extra surviving product at the
output costs a distinct binary merge above the product layer. The independent-set
restriction converts the original inner ANDs to gates with at most one operand.
-/

namespace InnerAndRestriction.Restricted
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open Finset WireCounting
open scoped Classical
variable {n : ℕ} (R : Restricted n)

noncomputable def products (w : ℕ) := (range R.circuit.gates.length).filter
  (fun j => Token.product j ∈ R.tokens w)

theorem products_input {w : ℕ} (hw : w<n) : R.products w=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j mem
  have h := (mem_filter.mp mem).2
  have startup : R.tokens w=R.source ⟨w,hw⟩ := R.tokens_input ⟨w,hw⟩
  rw [startup] at h
  unfold source at h
  split_ifs at h <;> simp at h

theorem tokens_below {a b : ℕ} (path : Relation.ReflTransGen
    (fun u v : ℕ => (R.instr u).op=GateOp.or ∧ n+v ∈ (R.instr u).inputs) a b) :
    R.tokens (n+b) ⊆ R.tokens (n+a) := by
  induction path with
  | refl => exact Subset.rfl
  | tail tail step ih =>
    intro t ht
    exact ih ((R.mem_tokens_sum step.1 _).mpr ⟨_,step.2,ht⟩)

noncomputable def productMerges := (range R.circuit.gates.length).filter (fun j =>
  (R.instr j).op=GateOp.or ∧ 2≤(R.instr j).inputs.toFinset.card ∧ (R.products (n+j)).Nonempty)

theorem product_merge_data {j : ℕ} (mem : j ∈ R.productMerges) :
    j<R.circuit.gates.length ∧ j ∉ innerAnds n R.circuit R.circuit.gates.length ∧
      (R.instr j).op=GateOp.or ∧ (R.products (n+j)).Nonempty := by
  obtain ⟨vj,add,two,live⟩ := mem_filter.mp mem
  refine ⟨mem_range.mp vj,?_,add,live⟩
  intro inner
  obtain ⟨_,below,mul⟩ := mem_filter.mp inner
  have le := (List.toFinset_card_le (l:=(R.instr j).inputs)).trans (R.alias_arity (mem_range.mp vj) below mul)
  omega

theorem count_product_merges : R.outputProducts.card ≤ R.productMerges.card+1 := by
  classical
  let t := R.circuit.gates.length
  let m := t+n
  let f (i : ℕ) : Finset ℕ := if i<t then {i} else R.products (i-t)
  let pay (j : ℕ) := (R.instr j).op=GateOp.or ∧ 2≤(R.instr j).inputs.toFinset.card ∧ (R.products (n+j)).Nonempty
  have shifted (w : ℕ) : f (t+w)=R.products w := by simp [f]
  have shifted_gate (j : ℕ) : f (m+j)=R.products (n+j) := by dsimp [m]; rw [Nat.add_assoc,shifted]
  have base (i : ℕ) (h : i < m) (_ : True) : (f i).card ≤ 1 := by
    by_cases dummy : i<t
    · simp [f,dummy]
    · have small : i-t<n := by dsimp [m] at h; omega
      simp [f,dummy,R.products_input small]
  have step (j : ℕ) (hj : j<t) (_ : True) : ∃ S : Finset ℕ,
      (∀ w ∈ S, w < m+j ∧ True) ∧ f (m+j) ⊆ totalLabels f S ∧
        S.card ≤ 1 + if pay j then 1 else 0 := by
    rcases R.algebra j with mul | add
    · refine ⟨{j},fun w hw => ⟨by have := mem_singleton.mp hw; dsimp [m]; omega,trivial⟩,?_,by simp⟩
      rw [shifted_gate]
      intro k hk
      have product := (mem_filter.mp hk).2
      rw [R.tokens_product mul,mem_singleton] at product
      have eq := Token.product.inj product
      subst k
      simp [totalLabels,f,hj]
    · by_cases live : (R.products (n+j)).Nonempty
      swap
      · exact ⟨∅,by simp,by rw [shifted_gate,not_nonempty_iff_eq_empty.mp live]; simp,by simp⟩
      let P := (R.instr j).inputs.toFinset
      let S := P.image (fun u => t+u)
      refine ⟨S,?_,?_,?_⟩
      · intro w hw
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        have before := R.back j u (List.mem_toFinset.mp hu)
        exact ⟨by dsimp [m]; omega,trivial⟩
      · rw [shifted_gate]
        intro k hk
        obtain ⟨bound,instr⟩ := mem_filter.mp hk
        obtain ⟨u,hu,on⟩ := (R.mem_tokens_sum add _).mp instr
        apply mem_biUnion.mpr
        refine ⟨t+u,mem_image_of_mem _ (List.mem_toFinset.mpr hu),?_⟩
        rw [shifted]
        exact mem_filter.mpr ⟨bound,on⟩
      · have upper : S.card ≤ P.card := card_image_le
        have cap : P.card ≤ 2 := (List.toFinset_card_le _).trans (R.arity j)
        by_cases many : 2≤P.card
        · rw [ite_eq_left (show pay j from ⟨add,many,live⟩)]
          omega
        · omega
  by_cases legal : R.circuit.output < n+t
  · let W : Finset ℕ := {t+R.circuit.output}
    have hw (w : ℕ) (h : w ∈ W) : w < m+t ∧ True := by
      have eq := mem_singleton.mp h
      exact ⟨by dsimp [m]; omega,trivial⟩
    have counted := merge_count m t f (fun _ => True) pay base step W hw
    have pp : ((range t).filter pay)=R.productMerges := by ext j; simp [productMerges,pay,t]
    rw [pp] at counted
    simpa only [W,totalLabels,singleton_biUnion,shifted,card_singleton,Nat.add_comm 1,
      products,outputProducts] using counted
  · have null : R.outputProducts=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j h
      have on := (R.mem_output _).mp h
      let k := R.circuit.output-n
      have eq : R.circuit.output=n+k := by dsimp [k]; omega
      have large : ¬k<R.circuit.gates.length := by change ¬k<t; omega
      have empty : R.instr k=⟨.or,[]⟩ := by simp [instr,large]
      rw [eq] at on
      obtain ⟨w,mem,_⟩ := (R.mem_tokens_sum (j:=k) (by rw [empty]) _).mp on
      simp [empty] at mem
    simp [null]

end InnerAndRestriction.Restricted
