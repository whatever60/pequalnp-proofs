module

public import PEqualNP.Research.TuranTransversal

/-! # Independent transversals beyond a prescribed set

The surviving choices in distinct parts are disjoint and compatible with
the starting set. A sparse list of cross conflicts can therefore be avoided
while adding exactly one new vertex per part.
-/

public section
namespace TuranIndependentExtension
open Finset SimpleGraph TuranTransversal
open scoped Classical
variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

def Independent (H : SimpleGraph V) (S : Finset V) := ∀ u∈S, ∀ v∈S, ¬H.Adj u v

theorem extend (H : SimpleGraph V) (S : Finset V) (A : I → Finset V) (L : ℕ)
    (bad : Finset (Constraint I V)) (stable : Independent H S)
    (size : ∀ i, L≤(A i).card) (few : bad.card<L*L)
    (cross : ∀ e∈bad, e.1.1≠e.2.1)
    (covers : ∀ i j, i≠j → ∀ u∈A i, ∀ v∈A j, H.Adj u v →
      ((i,u),(j,v))∈bad ∨ ((j,v),(i,u))∈bad)
    (apart : ∀ i j, i≠j → Disjoint (A i) (A j))
    (newVertex : ∀ i, Disjoint S (A i))
    (eligible : ∀ i v, v∈A i → ∀ u∈S, ¬H.Adj u v) :
    ∃ T : Finset V, S⊆T ∧ T.card=S.card+Fintype.card I ∧ Independent H T := by
  classical
  obtain ⟨f,valid,avoids⟩ := choose_avoiding A bad L size few cross
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (apart i j ne) (valid i) (eq ▸ valid j)
  let N := univ.image f
  have sep : Disjoint S N := by
    apply Finset.disjoint_left.mpr
    intro v vs vn
    obtain ⟨i,_,rfl⟩ := mem_image.mp vn
    exact Finset.disjoint_left.mp (newVertex i) vs (valid i)
  have pair (i j : I) : ¬H.Adj (f i) (f j) := by
    intro edge
    have ne : i≠j := fun eq => edge.ne (congrArg f eq)
    obtain actual|reverse := covers i j ne _ (valid i) _ (valid j) edge
    · exact avoids _ actual ⟨rfl,rfl⟩
    · exact avoids _ reverse ⟨rfl,rfl⟩
  refine ⟨S∪N,subset_union_left,?_,?_⟩
  · rw [card_union_of_disjoint sep,card_image_of_injective _ inj,card_univ]
  · intro u hu v hv
    rcases mem_union.mp hu with us|un <;> rcases mem_union.mp hv with vs|vn
    · exact stable u us v vs
    · obtain ⟨i,_,rfl⟩ := mem_image.mp vn
      exact eligible i _ (valid i) _ us
    · obtain ⟨i,_,rfl⟩ := mem_image.mp un
      exact fun e => eligible i _ (valid i) _ vs e.symm
    · obtain ⟨i,_,rfl⟩ := mem_image.mp un
      obtain ⟨j,_,rfl⟩ := mem_image.mp vn
      exact pair i j

theorem core_bound {J : Type*} [Fintype J] (H : SimpleGraph V) (W : Finset V) (r : ℕ)
    (globalBound : ∀ S : Finset V, Independent H S → S.card≤r+Fintype.card J)
    (canExtend : ∀ S⊆W, Independent H S →
      ∃ T : Finset V, T.card=S.card+Fintype.card J ∧ Independent H T) :
    ∀ S⊆W, Independent H S → S.card≤r := by
  intro S sub st
  obtain ⟨T,sz,ok⟩ := canExtend S sub st
  have bound := globalBound T ok
  omega

end TuranIndependentExtension
