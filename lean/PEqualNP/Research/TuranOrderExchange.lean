module

public import Mathlib

/-! # Local order changes on an induced three-vertex path

When its three vertices precede all their external neighbors, putting the
center last gains one independent vertex unless it was last already. The
retention status of every vertex outside the three is unchanged.
-/

public section
namespace TuranOrderExchange
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] (H : SimpleGraph V)

@[expose] def first (r : V → ℕ) (v : V) := ∀ u, H.Adj v u → r v<r u
def early (r : V → ℕ) (T : Finset V) :=
  ∀ v∈T, ∀ u∉T, H.Adj v u → r v<r u

theorem internal (r : V → ℕ) (T : Finset V) (e : early H r T) (v : V) (hv : v∈T) :
    first H r v ↔ ∀ u∈T, H.Adj v u → r v<r u := by
  refine ⟨fun h u _ => h u,fun h u edge => ?_⟩
  by_cases inT : u∈T
  · exact h u inT edge
  · exact e v hv u inT edge

theorem outside (r s : V → ℕ) (T : Finset V) (er : early H r T) (es : early H s T)
    (same : ∀ v∉T, r v=s v) (v : V) (hv : v∉T) :
    first H r v ↔ first H s v := by
  by_cases touches : ∃ u∈T, H.Adj u v
  · obtain ⟨u,ut,edge⟩ := touches
    exact ⟨fun f => (not_lt_of_ge (er _ ut _ hv edge).le (f _ edge.symm)).elim,
      fun f => (not_lt_of_ge (es _ ut _ hv edge).le (f _ edge.symm)).elim⟩
  · have off (u : V) (edge : H.Adj v u) : u∉T := fun ut => touches ⟨u,ut,edge.symm⟩
    exact ⟨fun f u edge => (same _ hv) ▸ (same _ (off u edge)) ▸ f u edge,
      fun f u edge => (same _ hv).symm ▸ (same _ (off u edge)).symm ▸ f u edge⟩

variable {a b c : V} (ab : H.Adj a b) (bc : H.Adj b c) (ac : a≠c) (gap : ¬H.Adj a c)
include ab bc ac gap

theorem triple_count (r : V → ℕ) (inj : Function.Injective r)
    (e : early H r {a,b,c}) :
    (({a,b,c} : Finset V).filter (first H r)).card=
      if r a<r b ∧ r c<r b then 2 else 1 := by
  classical
  have ea : first H r a ↔ r a<r b := by
    rw [internal H r {a,b,c} e a (by simp)]
    refine ⟨fun f => f _ (by simp) ab,?_⟩
    intro h u hu edge
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact (edge.ne rfl).elim
    · exact h
    · exact (gap edge).elim
  have eb : first H r b ↔ r b<r a ∧ r b<r c := by
    rw [internal H r {a,b,c} e b (by simp)]
    refine ⟨fun f => ⟨f _ (by simp) ab.symm,f _ (by simp) bc⟩,?_⟩
    intro h u hu edge
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.1
    · exact (edge.ne rfl).elim
    · exact h.2
  have ec : first H r c ↔ r c<r b := by
    rw [internal H r {a,b,c} e c (by simp)]
    refine ⟨fun f => f _ (by simp) bc.symm,?_⟩
    intro h u hu edge
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact (gap edge.symm).elim
    · exact h
    · exact (edge.ne rfl).elim
  have ane := inj.ne_iff.mpr ab.ne
  have bne := inj.ne_iff.mpr bc.ne
  rcases lt_or_gt_of_ne ane with one|one <;> rcases lt_or_gt_of_ne bne with two|two <;>
    simp [filter_insert,filter_singleton,ea,eb,ec,one,two,not_lt_of_gt one,not_lt_of_gt two,
      ab.ne,bc.ne,ac]

variable [Fintype V]
@[expose] noncomputable def selected (r : V → ℕ) := univ.filter (first H r)

theorem gain (r s : V → ℕ) (ri : Function.Injective r) (si : Function.Injective s)
    (er : early H r {a,b,c}) (es : early H s {a,b,c})
    (same : ∀ v∉({a,b,c} : Finset V), r v=s v) (last : s a<s b ∧ s c<s b) :
    (selected H s).card=(selected H r).card+(if r a<r b ∧ r c<r b then 0 else 1) := by
  classical
  let T : Finset V := {a,b,c}
  have rest : selected H r\T=selected H s\T := by
    ext v
    by_cases vt : v∈T
    · simp [vt]
    · simpa [selected,vt] using outside H r s T er es same v vt
  have part (p : V → ℕ) : selected H p∩T=T.filter (first H p) := by
    ext v; simp [selected,and_comm]
  have nr := card_sdiff_add_card_inter (selected H r) T
  have ns := card_sdiff_add_card_inter (selected H s) T
  rw [rest,part] at nr
  rw [part] at ns
  have cr := triple_count H ab bc ac gap r ri er
  have cs := triple_count H ab bc ac gap s si es
  change (T.filter (first H r)).card=_ at cr
  change (T.filter (first H s)).card=_ at cs
  rw [if_pos last] at cs
  by_cases good : r a<r b ∧ r c<r b <;> simp [good] at cr ⊢ <;> omega

end TuranOrderExchange
