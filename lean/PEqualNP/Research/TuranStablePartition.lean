module

public import Mathlib

/-! # Füredi's finite Turán stability estimate

In the conflict graph, take the closed neighborhood of a minimum-degree
vertex and repeat on the remainder. The selected centers are independent.
At each step the edges to later blocks pay twice for the internal holes.
-/

public section

namespace TuranStablePartition
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] (H : SimpleGraph V)

noncomputable def weight (A B : Finset V) : ℕ :=
  ∑ u∈A, ∑ v∈B, if H.Adj u v then 1 else 0

def completeWeight (A : Finset V) := A.card*(A.card-1)
noncomputable def holes (A : Finset V) := completeWeight A-weight H A A
noncomputable def neighbors (S : Finset V) (u : V) := S.filter (H.Adj u)

theorem weight_rows (A B : Finset V) :
    weight H A B=∑ u∈A, (neighbors H B u).card := by
  classical
  unfold weight neighbors
  simp [Finset.sum_boole]

theorem weight_comm (A B : Finset V) : weight H A B=weight H B A := by
  unfold weight
  rw [sum_comm]
  simp_rw [H.adj_comm]

theorem weight_union_left (A B R : Finset V) (dis : Disjoint A B) :
    weight H (A∪B) R=weight H A R+weight H B R := by
  classical
  exact sum_union dis

theorem weight_union_right (A B R : Finset V) (dis : Disjoint A B) :
    weight H R (A∪B)=weight H R A+weight H R B := by
  rw [weight_comm H R,weight_union_left H _ _ _ dis,weight_comm H A R,weight_comm H B R]

theorem weight_le_complete (S : Finset V) : weight H S S≤completeWeight S := by
  classical
  rw [weight_rows]
  calc
    _ ≤ ∑ _u∈S, (S.card-1) := by
      apply sum_le_sum
      intro u hu
      have sub : neighbors H S u⊆S.erase u := by
        intro v hv
        have hv' := mem_filter.mp hv
        exact mem_erase.mpr ⟨hv'.2.ne.symm,hv'.1⟩
      simpa [card_erase_of_mem hu] using card_le_card sub
    _ = _ := by simp [completeWeight]

/-- Counts use ordered pairs, so each undirected internal hole contributes two. -/
theorem greedy_partition (S : Finset V) :
    ∃ (blocks : List (Finset V)) (centers : Finset V),
      (∀ A∈blocks, A.Nonempty ∧ A⊆S) ∧ blocks.Pairwise Disjoint ∧
      (∀ v∈S, ∃ A∈blocks, v∈A) ∧ centers⊆S ∧ Hᶜ.IsClique (centers : Set V) ∧
      centers.card=blocks.length ∧
      (blocks.map (fun A => completeWeight A+holes H A)).sum≤weight H S S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S=∅
    · subst S
      exact ⟨[],∅,by simp,by simp,by simp,Subset.rfl,by simp,by simp,by simp⟩
    obtain ⟨v,vs,least⟩ := S.exists_min_image (fun u => (neighbors H S u).card)
      (nonempty_iff_ne_empty.mpr empty)
    let P := insert v (neighbors H S v)
    let R := S\P
    have vp : v∈P := mem_insert_self ..
    have ps : P⊆S := insert_subset vs (filter_subset ..)
    have rs : R⊆S := sdiff_subset
    have vr : v∉R := fun h => (mem_sdiff.mp h).2 vp
    have lt : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨rs,fun eq => vr (eq ▸ vs)⟩
    have dis : Disjoint P R := disjoint_left.mpr (fun _ hp hr => (mem_sdiff.mp hr).2 hp)
    have splitS : P∪R=S := sup_sdiff_cancel_right ps
    have notSelf : v∉neighbors H S v := fun h => H.loopless.irrefl v (mem_filter.mp h).2
    have pcard : P.card=(neighbors H S v).card+1 := card_insert_of_notMem notSelf
    have step : completeWeight P≤weight H P S := by
      rw [weight_rows]
      calc
        _ = ∑ _u∈P, (neighbors H S v).card := by simp [completeWeight,pcard]
        _ ≤ _ := sum_le_sum (fun u hu => least u (ps hu))
    have splitP : weight H P S=weight H P P+weight H P R := by
      calc
        _ = weight H P (P∪R) := congrArg (weight H P) splitS.symm
        _ = _ := weight_union_right H _ _ _ dis
    have splitR : weight H R S=weight H P R+weight H R R := by
      calc
        _ = weight H R (P∪R) := congrArg (weight H R) splitS.symm
        _ = weight H R P+weight H R R := weight_union_right H _ _ _ dis
        _ = _ := by rw [weight_comm H R P]
    have total : weight H S S=weight H P S+weight H R S := by
      calc
        _ = weight H (P∪R) S := congrArg (fun A => weight H A S) splitS.symm
        _ = _ := weight_union_left H _ _ _ dis
    obtain ⟨L,I,inc,pair,cover,isub,stable,count,cost⟩ := ih R lt
    have vi : v∉I := fun h => vr (isub h)
    have noEdge (u : V) (hu : u∈I) : ¬H.Adj v u := by
      intro adj
      exact (mem_sdiff.mp (isub hu)).2 (mem_insert_of_mem (mem_filter.mpr ⟨rs (isub hu),adj⟩))
    refine ⟨P::L,insert v I,?_,?_,?_,insert_subset vs (isub.trans rs),?_,?_,?_⟩
    · intro A mem
      rcases List.mem_cons.mp mem with rfl|ha
      · exact ⟨⟨v,vp⟩,ps⟩
      · exact ⟨(inc A ha).1,(inc A ha).2.trans rs⟩
    · exact List.pairwise_cons.mpr ⟨fun A ha => dis.mono_right (inc A ha).2,pair⟩
    · intro u hu
      by_cases up : u∈P
      · exact ⟨P,List.mem_cons_self,up⟩
      · obtain ⟨A,al,ua⟩ := cover u (mem_sdiff.mpr ⟨hu,up⟩)
        exact ⟨A,List.mem_cons_of_mem _ al,ua⟩
    · intro u hu w hw ne
      rcases mem_insert.mp hu with rfl|ui <;> rcases mem_insert.mp hw with rfl|wi
      · exact (ne rfl).elim
      · exact ⟨ne,noEdge _ wi⟩
      · exact ⟨ne,fun adj => noEdge _ ui adj.symm⟩
      · exact stable ui wi ne
    · simp [card_insert_of_notMem vi,count]
    · simp only [List.map_cons,List.sum_cons]
      have small := weight_le_complete H P
      unfold holes at *
      omega

end TuranStablePartition
