module

public import PEqualNP.Research.TuranOrderExchange

/-! # Recovering independent sets by ordering the noncomplete components

In every isolated clique exactly its earliest vertex survives the order test.
All other vertices lie on induced three-vertex paths. An order that puts an
independent set first among vertices outside isolated cliques therefore keeps
at least as many vertices as that independent set contains.
-/

public section
namespace TuranOrderCore
open Finset SimpleGraph TuranOrderExchange
open scoped Classical
variable {V : Type*} [DecidableEq V] (H : SimpleGraph V)

def close (v u : V) := v=u ∨ H.Adj v u

theorem close_symm {v u : V} (h : close H v u) : close H u v :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

/-- Every vertex in the closed neighborhood has the same closed neighborhood. -/
def isolated (v : V) := ∀ u, close H v u → ∀ x, close H v x ↔ close H u x

def onPath (v : V) :=
  (∃ a b, H.Adj v a ∧ H.Adj v b ∧ a≠b ∧ ¬H.Adj a b) ∨
  (∃ a b, H.Adj v a ∧ H.Adj a b ∧ v≠b ∧ ¬H.Adj v b)

theorem isolated_of_off_path (v : V) (off : ¬onPath H v) : isolated H v := by
  intro u vu x
  obtain rfl|vu := vu
  · rfl
  constructor
  · rintro (rfl|vx)
    · exact Or.inr vu.symm
    · by_contra h
      exact off (Or.inl ⟨u,x,vu,vx,fun eq => h (Or.inl eq),fun ux => h (Or.inr ux)⟩)
  · rintro (rfl|ux)
    · exact Or.inr vu
    · by_contra h
      exact off (Or.inr ⟨u,x,vu,ux,fun eq => h (Or.inl eq),fun vx => h (Or.inr vx)⟩)

theorem neighbor_isolated {v u : V} (c : isolated H v) (vu : close H v u) :
    isolated H u := by
  intro w uw x
  exact (c u vu x).symm.trans (c w ((c u vu w).mpr uw) x)

variable [Fintype V]

theorem earliest (r : V → ℕ) (ri : Function.Injective r) (v : V) (c : isolated H v) :
    ∃ w, close H v w ∧ first H r w := by
  classical
  let N := univ.filter (close H v)
  have vn : v∈N := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  obtain ⟨w,wm,least⟩ := N.exists_min_image r ⟨v,vn⟩
  have vw := (mem_filter.mp wm).2
  refine ⟨w,vw,fun x wx => ?_⟩
  have vx := (c w vw x).mpr (Or.inr wx)
  exact lt_of_le_of_ne (least _ (mem_filter.mpr ⟨mem_univ _,vx⟩)) (ri.ne_iff.mpr wx.ne)

theorem capture (r : V → ℕ) (ri : Function.Injective r) (S : Finset V)
    (ind : ∀ v∈S, ∀ u∈S, ¬H.Adj v u)
    (before : ∀ v∈S, ¬isolated H v → ∀ u∉S, ¬isolated H u → r v<r u) :
    S.card≤(selected H r).card := by
  classical
  have pick (v : V) (vs : v∈S) :
      ∃ w, close H v w ∧ first H r w ∧ (¬isolated H v → w=v) := by
    by_cases c : isolated H v
    · obtain ⟨w,vw,early⟩ := earliest H r ri v c
      exact ⟨w,vw,early,fun bad => (bad c).elim⟩
    · refine ⟨v,Or.inl rfl,fun u edge => ?_,fun _ => rfl⟩
      have us : u∉S := fun h => ind v vs u h edge
      exact before v vs c u us (fun iso => c (neighbor_isolated H iso (Or.inr edge.symm)))
  choose f near kept fixed using pick
  apply card_le_card_of_injOn (fun v => if h : v∈S then f v h else v)
  · intro v vs
    change v∈S at vs
    change (if h : v∈S then f v h else v)∈selected H r
    simpa [vs,selected] using kept v vs
  · intro v vs u us eq
    change v∈S at vs
    change u∈S at us
    change (if h : v∈S then f v h else v)=(if h : u∈S then f u h else u) at eq
    simp only [dite_eq_left vs,dite_eq_left us] at eq
    by_cases cv : isolated H v
    · have vu := (cv _ (near v vs) u).mpr (eq.symm ▸ close_symm H (near u us))
      exact vu.elim id (fun edge => (ind v vs u us edge).elim)
    · by_cases cu : isolated H u
      · have uv := (cu _ (near u us) v).mpr (eq ▸ close_symm H (near v vs))
        exact uv.elim Eq.symm (fun edge => (ind u us v vs edge).elim)
      · simpa [fixed v vs cv,fixed u us cu] using eq

end TuranOrderCore
