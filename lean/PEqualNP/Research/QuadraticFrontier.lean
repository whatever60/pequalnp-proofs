import PEqualNP.Outside.L_meta_1491
import PEqualNP.Outside.L_meta_18952
import PEqualNP.Outside.L_meta_6238
import PEqualNP.Outside.L_meta_7077
import PEqualNP.Outside.L_meta_8103

/-!
# What the general accounting conjecture would imply

The quantifier in L-meta-18886 ranges over all graphs with no four-cycle.
Combining it with the already checked zero- and one-dirty-gate cases yields an
edge-plus-cover lower bound for every binary monotone circuit on those graphs.
The unproved premise is explicit throughout.
-/

namespace QuadraticFrontier
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)

/-- The conclusion of the desk's universal conjecture at one graph and circuit. -/
def Accounting : Prop :=
  ∃ T : Finset (Fin n), CoverPromise.IsVertexCover G T ∧ T.card + (Ustar G C).card ≤
    (tops G C \ centreless G C).card + 2*(centreless G C).card + (junk G C).card +
      (orN G C \ lam G C).card

/-- The exact mathematical premise of L-meta-18886. -/
def Conjecture : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (D : Circuit),
    NoFourCycle H → H.edgeFinset.Nonempty → IsLeastAO H D → TopForm H D →
      2 ≤ (junk H D).card → Accounting H D

theorem top_accounting (hyp : Conjecture) (h4 : NoFourCycle G) (hne : G.edgeFinset.Nonempty)
    (least : IsLeastAO G C) (normal : TopForm G C) : Accounting G C := by
  classical
  by_cases nonempty : (Ustar G C).Nonempty
  · by_cases many : 2 ≤ (junk G C).card
    · exact hyp n G C h4 hne least normal many
    · have positive : 0 < (junk G C).card := by
        by_contra no
        have emp : junk G C = ∅ := card_eq_zero.mp (by omega)
        have vanish := (Outside.L_meta_7077 n G C h4 least normal).2.1 emp
        exact nonempty.ne_empty vanish
      exact Outside.L_meta_8103 n G C h4 hne least normal nonempty (by omega)
  · have empty : Ustar G C = ∅ := not_nonempty_iff_eq_empty.mp nonempty
    obtain ⟨S,size,cover⟩ := Outside.L_meta_6238 n G C h4 least
    refine ⟨S,fun u v edge => cover u v edge (by simp [empty]),?_⟩
    rw [empty,card_empty,add_zero]
    omega

/-- A least circuit, before putting it in top form, already pays the full
edge-plus-cover bound if the universal accounting conjecture holds. -/
theorem least_lower (hyp : Conjecture) (h4 : NoFourCycle G) (hne : G.edgeFinset.Nonempty)
    (least : IsLeastAO G C) :
    ∃ T : Finset (Fin n), CoverPromise.IsVertexCover G T ∧
      G.edgeFinset.card + T.card ≤ C.size + 1 := by
  obtain ⟨D,dleast,form,same,_,charge⟩ := Outside.L_meta_18952 n G C h4 hne least
  obtain ⟨T,cov,cost⟩ := top_accounting G D hyp h4 hne dleast form
  exact ⟨T,cov,by omega⟩

/-- The same implication for an arbitrary circuit of the specified basis. -/
theorem circuit_lower (hyp : Conjecture) (h4 : NoFourCycle G) (hne : G.edgeFinset.Nonempty)
    (ao : IsAO2 n C) (computes : circuitFun n C = graphFun G ∅) :
    ∃ T : Finset (Fin n), CoverPromise.IsVertexCover G T ∧
      G.edgeFinset.card + T.card ≤ C.size + 1 := by
  classical
  let good (s : ℕ) := ∃ D : Circuit, IsAO2 n D ∧ circuitFun n D = graphFun G ∅ ∧ D.size = s
  have occ : ∃ s, good s := ⟨C.size,C,ao,computes,rfl⟩
  obtain ⟨D,dao,dfun,ds⟩ := Nat.find_spec occ
  have least : IsLeastAO G D := ⟨dao,dfun,fun F fAO ffun => by
    rw [ds]
    exact Nat.find_min' occ (show good F.size from ⟨F,fAO,ffun,rfl⟩)⟩
  obtain ⟨T,cov,bound⟩ := least_lower G D hyp h4 hne least
  exact ⟨T,cov,bound.trans (Nat.add_le_add_right (least.2.2 C ao computes) 1)⟩

end QuadraticFrontier
