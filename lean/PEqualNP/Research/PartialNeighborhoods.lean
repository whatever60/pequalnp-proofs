import PEqualNP.Research.WireCounting

/-!
# Partial Boolean sums with overlapping reference sets

For each reference set U, outputs can accept some singleton inputs from U. All
these outputs must vanish when every variable of U is zero. If distinct reference
sets intersect in at most one vertex, each OR gate can be charged to at most one
reference set. The bound allows multiple outputs for each set and counts OR gates.
-/

namespace PartialNeighborhoods
open Finset WireCounting
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def one (a : α) (i : α) : Bool := decide (i=a)
noncomputable def outside (U : Finset α) (i : α) : Bool := decide (i∉U)

structure Program (α : Type*) [Fintype α] [DecidableEq α] where
  inputs : ℕ
  gates : ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  isOr : ℕ → Bool
  read : (α → Bool) → ℕ → Bool
  earlier : ∀ j<gates, left j < inputs+j ∧ right j < inputs+j
  step : ∀ j<gates, ∀ x, read x (inputs+j) =
    if isOr j then (read x (left j) || read x (right j)) else (read x (left j) && read x (right j))
  mono : ∀ x y : α → Bool, x≤y → ∀ w, read x w=true → read y w=true
  atomic : ∀ w < inputs, (univ.filter (fun a => read (one a) w=true)).card ≤ 1

namespace Program
variable (A : Program α)

noncomputable def singles (w : ℕ) := univ.filter (fun a => A.read (one a) w=true)

@[simp] theorem mem_singles {w : ℕ} {u : α} : u ∈ A.singles w ↔ A.read (one u) w=true :=
  by simp [singles]

def silent (U : Finset α) (w : ℕ) := A.read (outside U) w=false

theorem safe_support {U : Finset α} {w : ℕ} (safe : A.silent U w) : A.singles w ⊆ U := by
  intro x on
  by_contra out
  have order : one x ≤ outside U := by
    intro a
    by_cases eq : a=x
    · subst a
      simp [one,outside,out]
    · simp [one,eq]
  have h := A.mono _ _ order w (A.mem_singles.mp on)
  exact Bool.noConfusion (safe.symm.trans h)

noncomputable def charges (inside : ℕ → Prop) (U : Finset α) := (range A.gates).filter
  (fun j => A.isOr j=true ∧ inside (A.inputs+j) ∧ A.silent U (A.inputs+j) ∧ 2≤(A.singles (A.inputs+j)).card)

theorem partial_count (inside : ℕ → Prop)
    (closed : ∀ j<A.gates, inside (A.inputs+j) → inside (A.left j) ∧ inside (A.right j))
    (U : Finset α) (W : Finset ℕ)
    (outputs : ∀ w ∈ W, w<A.inputs+A.gates ∧ inside w ∧ A.silent U w) :
    (totalLabels A.singles W).card ≤ W.card + (A.charges inside U).card := by
  unfold charges
  refine (merge_count A.inputs A.gates A.singles (fun w => inside w ∧ A.silent U w)
    (fun j => A.isOr j=true ∧ inside (A.inputs+j) ∧ A.silent U (A.inputs+j) ∧
      2≤(A.singles (A.inputs+j)).card) (fun w hw _ => A.atomic w hw) ?_ W outputs).trans
      (Nat.add_le_add_left (card_le_card (fun _ h => mem_filter.mpr (mem_filter.mp h))) _)
  intro j hj ⟨domain,quiet⟩
  let w := A.inputs+j
  let a := A.left j
  let b := A.right j
  have ab := A.earlier j hj
  have dom := closed j hj domain
  have ev := A.step j hj
  cases op : A.isOr j with
  | false =>
    have value (x : α→Bool) : A.read x w=(A.read x a && A.read x b) := by simpa [op,w,a,b] using ev x
    have choose (c : ℕ) (lt : c<w) (ins : inside c) (s : A.silent U c)
        (sub : A.singles w ⊆ A.singles c) :
        ∃ P : Finset ℕ, (∀ h ∈ P, h<w ∧ inside h ∧ A.silent U h) ∧
          A.singles w ⊆ totalLabels A.singles P ∧
          P.card ≤ 1 + if false=true ∧ inside w ∧ A.silent U w ∧ 2≤(A.singles w).card then 1 else 0 := by
      refine ⟨{c},?_,?_,by simp⟩
      · intro h hh
        simpa only [mem_singleton.mp hh] using And.intro lt ⟨ins,s⟩
      · simpa [totalLabels] using sub
    have base : (A.read (outside U) a && A.read (outside U) b)=false :=
      (value _).symm.trans quiet
    by_cases off : A.read (outside U) a = false
    · exact choose a ab.1 dom.1 off fun u hu => A.mem_singles.mpr ((Bool.and_eq_true_iff.mp
        ((value _).symm.trans (A.mem_singles.mp hu))).1)
    · have offb : A.read (outside U) b=false := by simpa [Bool.eq_true_of_not_eq_false off] using base
      exact choose b ab.2 dom.2 offb fun u hu => A.mem_singles.mpr ((Bool.and_eq_true_iff.mp
        ((value _).symm.trans (A.mem_singles.mp hu))).2)
  | true =>
    have value (x : α→Bool) : A.read x w=(A.read x a || A.read x b) := by simpa [op,w,a,b] using ev x
    have both := Bool.or_eq_false_iff.mp ((value _).symm.trans quiet)
    have union : A.singles w=A.singles a ∪ A.singles b := by
      ext u
      simp only [A.mem_singles,mem_union,value,Bool.or_eq_true]
    by_cases big : 2≤(A.singles w).card
    · refine ⟨{a,b},?_,?_,?_⟩
      · intro h hh
        rcases mem_insert.mp hh with rfl | hb
        · exact ⟨ab.1,dom.1,both.1⟩
        · have eq := mem_singleton.mp hb
          exact eq ▸ (show b<w ∧ inside b ∧ A.silent U b from ⟨ab.2,dom.2,both.2⟩)
      · change A.singles w ⊆ totalLabels A.singles {a,b}
        simp only [totalLabels,biUnion_insert,singleton_biUnion,union,subset_refl]
      · have cap := card_insert_le a ({b} : Finset ℕ)
        rw [card_singleton] at cap
        rw [ite_eq_left (show true=true ∧ inside w ∧ A.silent U w ∧ 2≤(A.singles w).card from ⟨rfl,domain,quiet,big⟩)]
        omega
    · have small : (A.singles w).card ≤ 1 := by omega
      obtain ⟨c,lt,inc,s,sub⟩ : ∃ c, c<w ∧ inside c ∧ A.silent U c ∧ A.singles w ⊆ A.singles c := by
        by_cases yes : (A.singles a).Nonempty
        · obtain ⟨v,hv⟩ := yes
          have all : v ∈ A.singles w := union ▸ mem_union_left _ hv
          refine ⟨a,ab.1,dom.1,both.1,fun u hu => ?_⟩
          exact (card_le_one.mp small u hu v all) ▸ hv
        · refine ⟨b,ab.2,dom.2,both.2,?_⟩
          simp [union,not_nonempty_iff_eq_empty.mp yes]
      refine ⟨{c},?_,?_,by simp⟩
      · intro h hh
        have eq := mem_singleton.mp hh
        exact eq ▸ (show c<w ∧ inside c ∧ A.silent U c from ⟨lt,inc,s⟩)
      · simpa [totalLabels] using sub

noncomputable def orGates (inside : ℕ → Prop) := (range A.gates).filter
  (fun j => A.isOr j=true ∧ inside (A.inputs+j))

theorem disjoint_charges (inside : ℕ → Prop) {U V : Finset α} (overlap : (U∩V).card ≤ 1) :
    Disjoint (A.charges inside U) (A.charges inside V) := by
  apply disjoint_left.mpr
  intro j hU hV
  obtain ⟨_,_,_,qU,big⟩ := mem_filter.mp hU
  obtain ⟨_,_,_,qV,_⟩ := mem_filter.mp hV
  have sub : A.singles (A.inputs+j) ⊆ U∩V := subset_inter (A.safe_support qU) (A.safe_support qV)
  have le := card_le_card sub
  omega

theorem family_count {ι : Type*} [DecidableEq ι] (B : Finset ι) (U : ι → Finset α) (W : ι → Finset ℕ)
    (inside : ℕ → Prop)
    (closed : ∀ j<A.gates, inside (A.inputs+j) → inside (A.left j) ∧ inside (A.right j))
    (overlap : ∀ i ∈ B, ∀ j ∈ B, i≠j → (U i∩U j).card≤1)
    (outputs : ∀ i∈B, ∀ w∈W i, w<A.inputs+A.gates ∧ inside w ∧ A.silent (U i) w) :
    ∑ i∈B, (totalLabels A.singles (W i)).card ≤ (∑ i∈B, (W i).card)+(A.orGates inside).card := by
  have all : B.biUnion (fun i => A.charges inside (U i)) ⊆ A.orGates inside := by
    intro j hj
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
    obtain ⟨bound,add,dom,_,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨bound,add,dom⟩
  have count := card_le_card all
  rw [card_biUnion (fun i hi j hj diff => A.disjoint_charges inside (overlap i hi j hj diff))] at count
  have costs := sum_le_sum (fun i hi => A.partial_count inside closed (U i) (W i) (outputs i hi))
  rw [sum_add_distrib] at costs
  omega

end Program
end PartialNeighborhoods
