module

public import Mathlib

/-! # Choosing one representative from every part under sparse cross conflicts

Each forbidden pair rules out at most a $1/L^2$ fraction of the choices
when every eligible class has at least $L$ vertices. The proof counts an
injection obtained by replacing the two coordinates of a failing choice.
-/

public section

namespace TuranTransversal
open Finset
open scoped Classical
variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

abbrev Constraint (I V : Type*) := (I × V) × (I × V)

noncomputable def cell (A : I → Finset V) (e : Constraint I V) :=
  (Fintype.piFinset A).filter (fun f => f e.1.1=e.1.2 ∧ f e.2.1=e.2.2)

theorem cell_bound (A : I → Finset V) (e : Constraint I V) (ne : e.1.1≠e.2.1) :
    (cell A e).card*(A e.1.1).card*(A e.2.1).card≤(Fintype.piFinset A).card := by
  classical
  obtain ⟨⟨i,a⟩,j,b⟩ := e
  change i≠j at ne
  let B := cell A ((i,a),(j,b))
  let P := (B ×ˢ A i) ×ˢ A j
  let repl (p : ((I → V) × V) × V) := Function.update (Function.update p.1.1 i p.1.2) j p.2
  have inside (p) (hp : p∈P) : repl p∈Fintype.piFinset A := by
    obtain ⟨⟨f,u⟩,v⟩ := p
    obtain ⟨h1,hv⟩ := mem_product.mp hp
    obtain ⟨hf,hu⟩ := mem_product.mp h1
    have ff := Fintype.mem_piFinset.mp (mem_filter.mp hf).1
    apply Fintype.mem_piFinset.mpr
    intro k
    by_cases kj : k=j
    · subst k; simpa [repl] using hv
    by_cases ki : k=i
    · subst k; simpa [repl,kj] using hu
    · simpa [repl,kj,ki] using ff k
  have inject : Set.InjOn repl (P : Set (((I → V) × V) × V)) := by
    rintro ⟨⟨f,u⟩,v⟩ hp ⟨⟨g,u'⟩,v'⟩ hq eq
    have hf := (mem_filter.mp (mem_product.mp (mem_product.mp hp).1).1).2
    have hg := (mem_filter.mp (mem_product.mp (mem_product.mp hq).1).1).2
    change f i=a ∧ f j=b at hf
    change g i=a ∧ g j=b at hg
    have uu : u=u' := by simpa [repl,ne] using congrFun eq i
    have vv : v=v' := by simpa [repl] using congrFun eq j
    have fg : f=g := by
      funext k
      by_cases ki : k=i
      · subst k; exact hf.1.trans hg.1.symm
      by_cases kj : k=j
      · subst k; exact hf.2.trans hg.2.symm
      · simpa [repl,ki,kj] using congrFun eq k
    simp [uu,vv,fg]
  have n := card_le_card (show P.image repl⊆Fintype.piFinset A from image_subset_iff.mpr inside)
  rw [card_image_of_injOn inject] at n
  simpa [P,B,card_product] using n

theorem choose_avoiding (A : I → Finset V) (bad : Finset (Constraint I V)) (L : ℕ)
    (size : ∀ i, L≤(A i).card) (few : bad.card<L*L)
    (cross : ∀ e∈bad, e.1.1≠e.2.1) :
    ∃ f : I → V, (∀ i, f i∈A i) ∧ ∀ e∈bad, ¬(f e.1.1=e.1.2 ∧ f e.2.1=e.2.2) := by
  classical
  let T := Fintype.piFinset A
  let F := bad.biUnion (cell A)
  have lpos : 0<L := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at few
  have nonempty (i : I) : (A i).Nonempty := card_pos.mp (lpos.trans_le (size i))
  choose u hu using nonempty
  have tp : 0<T.card := card_pos.mpr ⟨u,Fintype.mem_piFinset.mpr hu⟩
  have one (e : Constraint I V) (mem : e∈bad) : (cell A e).card*(L*L)≤T.card := by
    obtain bound := cell_bound A e (cross e mem)
    calc
      _ ≤ (cell A e).card*((A e.1.1).card*(A e.2.1).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (size _) (size _))
      _ ≤ _ := by simpa only [Nat.mul_assoc] using bound
  have sum : F.card*(L*L)≤bad.card*T.card := calc
    _ ≤ (∑ e∈bad,(cell A e).card)*(L*L) := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ e∈bad, (cell A e).card*(L*L) := sum_mul ..
    _ ≤ ∑ _e∈bad,T.card := sum_le_sum one
    _ = _ := by simp
  have lt : F.card<T.card := by
    by_contra! le
    have low := Nat.mul_le_mul_right (L*L) le
    have strict := Nat.mul_lt_mul_of_pos_right few tp
    rw [Nat.mul_comm (L*L) T.card] at strict
    omega
  obtain ⟨f,ft,fn⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨f,Fintype.mem_piFinset.mp ft,fun e mem clash => ?_⟩
  exact fn (mem_biUnion.mpr ⟨e,mem,mem_filter.mpr ⟨ft,clash⟩⟩)

end TuranTransversal
