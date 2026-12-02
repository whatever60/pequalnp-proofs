module

public import Mathlib

/-! # What a monotone vertex-valued clique witness can encode

A globally sound monotone set of vertices requires a fixed endpoint to
check every possible edge. Such maps are dominated by tournament tests.
On the anchored product promise, a complete family needs one map per
tuple, although deciding whether a tuple exists is an AND of ORs.
-/

public section
namespace MonotoneCliqueWitness
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [LinearOrder V]

def avoid (u v : V) : SimpleGraph V where
  Adj x y := x≠y ∧ ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u))
  symm := ⟨fun _ _ h => ⟨h.1.symm,by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem avoid_symm (u v : V) : avoid u v=avoid v u := by
  ext x y
  simp [avoid,or_comm]

theorem le_avoid (G : SimpleGraph V) {u v : V} (missing : ¬G.Adj u v) : G≤avoid u v := by
  intro x y edge
  refine ⟨edge.ne,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact missing edge
  · exact missing edge.symm

/-- R u v means that selection of u requires the edge uv. Each unordered
pair has precisely one designated endpoint. -/
theorem tournament_bound (F : SimpleGraph V → Finset V) (mono : Monotone F)
    (sound : ∀ G : SimpleGraph V, G.IsClique (F G : Set V)) :
    ∃ R : V → V → Prop,
      (∀ u v, u≠v → (R u v ↔ ¬R v u)) ∧
      (∀ G u, u∈F G → ∀ v, R u v → G.Adj u v) := by
  let R (u v : V) := u≠v ∧ u∉F (avoid u v) ∧ (v∈F (avoid u v) ∨ u<v)
  refine ⟨R,?_,?_⟩
  · intro u v ne
    have missing : ¬(u∈F (avoid u v) ∧ v∈F (avoid u v)) := by
      rintro ⟨a,b⟩
      exact (sound _ a b ne).2 (Or.inl ⟨rfl,rfl⟩)
    dsimp [R]
    rw [avoid_symm v u]
    by_cases a : u∈F (avoid u v) <;> by_cases b : v∈F (avoid u v) <;>
      simp_all [ne.symm,lt_iff_le_and_ne] <;> order
  · intro G u selected v ask
    by_contra no
    exact ask.2.1 (mono (le_avoid G no) selected)

/-- In any fixed set of vertices, at most one vertex can ignore all edges
to the others according to a tournament, irrespective of the tournament. -/
theorem unique_source (R : V → V → Prop)
    (tour : ∀ u v, u≠v → (R u v ↔ ¬R v u)) (S : Finset V) (u v : V)
    (us : u∈S) (vs : v∈S)
    (first : ∀ w∈S, w≠u → ¬R u w) (second : ∀ w∈S, w≠v → ¬R v w) : u=v := by
  by_contra ne
  exact first v vs (Ne.symm ne) ((tour u v ne).mpr (second u us ne))

variable {I Q J : Type*} [Fintype I] [Fintype Q] [Fintype J] [DecidableEq I] [DecidableEq Q]

/-- At the most permissive input each normal part is still a conflict
clique. A monotone witness can therefore choose at most one candidate in
each part throughout the port subcube. -/
theorem tuple_lower (F : J → Finset (I × Q) → Finset (I × Q))
    (mono : ∀ j, Monotone (F j))
    (valid : ∀ j i u v, (i,u)∈F j univ → (i,v)∈F j univ → u=v)
    (covers : ∀ w : I → Q, ∃ j, ∀ i, (i,w i)∈F j (univ.image (fun t => (t,w t)))) :
    Fintype.card Q^Fintype.card I≤Fintype.card J := by
  classical
  choose assign hit using covers
  have top (w : I → Q) (i : I) : (i,w i)∈F (assign w) univ :=
    mono (assign w) (subset_univ _) (hit w i)
  have inj : Function.Injective assign := by
    intro u v eq
    funext i
    exact valid (assign u) i _ _ (top u i) (eq.symm ▸ top v i)
  simpa using Fintype.card_le_of_injective assign inj

end MonotoneCliqueWitness
