import PEqualNP.Research.AdjointSweep
import PEqualNP.Research.ProjectedGates

/-! # Boolean linearization about the all-zero line input

The original circuit, projected to its point variables, supplies all product-rule
guards. Only ORs merging incomparable Boolean functions need be counted in this
forward pass. The reverse flow is defined for arbitrary binary circuits.
-/

namespace ReverseLinearFlow
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943.Base
open Finset WeightedCircuit PartialNeighborhoods ProjectedGates
open scoped Classical

variable {n : ℕ}

def Incomparable (f h : Fn n) := ¬f≤h ∧ ¬h≤f

private theorem or_of_le {f h : Fn n} (le : f≤h) : (fun x => f x || h x)=h := by
  funext x
  have bound := le x
  cases a : f x <;> cases b : h x <;> simp_all
  exact (by decide : ¬(true≤false)) bound

private theorem union_cost (G : List Gate) (wf : WFX n G) (f h : Fn n)
    (hf : Good n G f) (hh : Good n G h) :
    ∃ H, WFX n H ∧ cost 0 H≤cost 0 G+(if Incomparable f h then 1 else 0) ∧
      Lift n G H ∧ Good n H (fun x => f x || h x) := by
  classical
  by_cases sub : f≤h
  · exact ⟨G,wf,by omega,fun _ g => g,by rw [or_of_le sub]; exact hh⟩
  by_cases rev : h≤f
  · have eq : (fun x => f x || h x)=f := by
      calc
        _ = (fun x => h x || f x) := by funext x; exact Bool.or_comm _ _
        _ = f := or_of_le rev
    exact ⟨G,wf,by omega,fun _ g => g,by rw [eq]; exact hf⟩
  exact (ite_eq_left (show Incomparable f h from ⟨sub,rev⟩)) ▸ combine_or 0 n G wf f h hf hh

namespace Program
variable (M : PartialNeighborhoods.Program (Fin n))

abbrev prior (w : ℕ) : Fn n := fun x => M.read x w

noncomputable def forwardCost (k : ℕ) := ∑ j∈range k,
  if M.isOr j=true ∧ Incomparable (prior M (M.left j)) (prior M (M.right j)) then 1 else 0

theorem project (k : ℕ) (hk : k≤M.gates) (src : ∀ w<M.inputs, Good n [] (prior M w)) :
    ∃ G, WFX n G ∧ cost 0 G≤forwardCost M k ∧ ∀ w < M.inputs+k, Good n G (prior M w) := by
  classical
  induction k with
  | zero =>
    refine ⟨[],⟨by simp,by intro j hj; simp at hj⟩,by simp [cost,forwardCost],?_⟩
    simpa using src
  | succ k ih =>
    obtain ⟨G,wf,cap,base⟩ := ih (by omega)
    have hj : k<M.gates := by omega
    have pred := M.earlier k hj
    have eq := M.step k hj
    have last : forwardCost M (k+1)=forwardCost M k+
        if M.isOr k=true ∧ Incomparable (prior M (M.left k)) (prior M (M.right k)) then 1 else 0 := by
      unfold forwardCost
      rw [sum_range_succ]
    have collect {H : List Gate} (keep : Lift n G H) (endval : Good n H (prior M (M.inputs+k))) :
        ∀ w < M.inputs+(k+1), Good n H (prior M w) := by
      intro w hw
      by_cases top : w=M.inputs+k
      · exact top ▸ endval
      · exact good_lift n G H _ keep (base w (by omega))
    cases op : M.isOr k with
    | false =>
      obtain ⟨H,hH,hc,keep,hg⟩ := mult_free G wf _ _ (base _ pred.1) (base _ pred.2)
      have e : prior M (M.inputs+k)=(fun x => prior M (M.left k) x && prior M (M.right k) x) := by
        funext x; simpa only [op,Bool.false_eq_true,ite_false] using eq x
      exact ⟨H,hH,by rw [last]; omega,collect keep (e ▸ hg)⟩
    | true =>
      obtain ⟨H,hH,hc,keep,hg⟩ := union_cost G wf _ _ (base _ pred.1) (base _ pred.2)
      have e : prior M (M.inputs+k)=(fun x => prior M (M.left k) x || prior M (M.right k) x) := by
        funext x; simpa only [op,ite_true] using eq x
      exact ⟨H,hH,by rw [last,op]; simp only [true_and] at *; omega,collect keep (e ▸ hg)⟩

/-- The entry in the derivative with respect to one operand is the other operand
at the base point for multiplication, and one for addition. -/
def guard (j t : ℕ) : Fn n := fun x => M.isOr j || M.read x t

def flow : Flow n where
  inputs := M.inputs
  gates := M.gates
  a := M.left
  b := M.right
  c := fun j => guard M j (M.right j)
  e := fun j => guard M j (M.left j)
  earlier := M.earlier

theorem guards (G : List Gate) (base : ∀ w < M.inputs+M.gates, Good n G (prior M w))
    (j : ℕ) (hj : j<M.gates) : Good n G ((flow M).c j) ∧ Good n G ((flow M).e j) := by
  have h := M.earlier j hj
  change Good n G (fun x => M.isOr j || M.read x (M.right j)) ∧ Good n G (fun x => M.isOr j || M.read x (M.left j))
  cases op : M.isOr j with
  | true => exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inl rfl)⟩
  | false => exact ⟨base (M.right j) (by omega),base (M.left j) (by omega)⟩

theorem linearize (out : ℕ) (valid : out < M.inputs+M.gates) (src : ∀ w<M.inputs, Good n [] (prior M w)) :
    ∃ H T, WFX n H ∧ T.represents H ∧ (∀ w∈T.keys, w < M.inputs) ∧
      (flow M).Propagates (Flow.seed out) T ∧ cost 0 H+T.keys.card ≤ forwardCost M M.gates+M.gates+1 := by
  obtain ⟨G,wf,cap,base⟩ := project M M.gates le_rfl src
  obtain ⟨H,T,valid',rep,ends,prop,bud⟩ := (flow M).adjoints out valid G wf (guards M G base)
  exact ⟨H,T,valid',rep,ends,prop,by change cost 0 H+T.keys.card≤cost 0 G+M.gates+1 at bud; omega⟩

theorem forwardCost_le : forwardCost M M.gates ≤ (M.orGates fun _ => True).card := by
  unfold forwardCost PartialNeighborhoods.Program.orGates
  rw [card_filter]
  apply sum_le_sum
  intro j _
  by_cases op : M.isOr j=true <;> simp [op] <;> split <;> omega

end Program
end ReverseLinearFlow
