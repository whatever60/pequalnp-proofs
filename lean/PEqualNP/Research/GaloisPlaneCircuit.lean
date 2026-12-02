import PEqualNP.Research.PlanePrimeStability
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! # The standard projective plane over a finite field in the circuit model

Points and lines are numbered projective vectors. Dot-product orthogonality
incarnates incidence, so a single stability statement also covers the dual.
-/

namespace PlaneAnchorCounting.GaloisPlane
open Finset Configuration
open scoped Classical LinearAlgebra.Projectivization
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

abbrev Point := ℙ K (Fin 3 → K)
abbrev degree := Fintype.card K
abbrev orderSize := (degree K)^2+degree K+1

theorem pointCount : Nat.card (Point K)=orderSize K := by
  have d := Projectivization.card_of_finrank K (Fin 3 → K) (n:=3) (by simp)
  simpa [Point,orderSize,degree,sum_range_succ,Nat.card_eq_fintype_card,add_comm,add_left_comm,add_assoc] using d

noncomputable def number : Point K ≃ Fin (orderSize K) := by
  letI := Fintype.ofFinite (Point K)
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (pointCount K))

def Incident (p l : Fin (orderSize K)) : Prop := (number K).symm p ∈ (number K).symm l

theorem symmetric (p l : Fin (orderSize K)) : Incident K p l ↔ Incident K l p :=
  Projectivization.orthogonal_comm

noncomputable def neighbors (l : Fin (orderSize K)) := univ.filter (fun p => Incident K p l)

@[simp] theorem mem_neighbors {p l : Fin (orderSize K)} : p∈neighbors K l ↔ Incident K p l := by
  simp only [neighbors,mem_filter,mem_univ,true_and]

theorem plane_order : Configuration.ProjectivePlane.order (Point K) (Point K)=degree K := by
  letI := Fintype.ofFinite (Point K)
  have eq := Configuration.ProjectivePlane.card_points (Point K) (Point K)
  have pk : Fintype.card (Point K)=orderSize K := Nat.card_eq_fintype_card.symm.trans (pointCount K)
  rw [pk] at eq
  unfold orderSize at eq
  let z := Configuration.ProjectivePlane.order (Point K) (Point K)
  change (degree K)^2+degree K+1=z^2+z+1 at eq
  change z=degree K
  rcases lt_trichotomy z (degree K) with h | h | h
  · nlinarith [Nat.mul_self_le_mul_self h.le]
  · exact h
  · nlinarith [Nat.mul_self_le_mul_self h.le]

theorem line_degree (l : Fin (orderSize K)) : (neighbors K l).card=degree K+1 := by
  classical
  let e : ↥(neighbors K l) ≃ {p : Point K // p∈(number K).symm l} :=
    { toFun := fun p => ⟨(number K).symm p,(mem_neighbors K).mp p.2⟩
      invFun := fun p => ⟨number K p,(mem_neighbors K).mpr (by simpa only [Incident,Equiv.symm_apply_apply] using p.2)⟩
      left_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply ..)
      right_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply ..) }
  have c := Nat.card_congr e
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at c
  exact c.trans ((Configuration.ProjectivePlane.pointCount_eq (Point K) ((number K).symm l)).trans (by rw [plane_order]))

theorem unique_line (p k : Fin (orderSize K)) (ne : p≠k) : ∃! l, p∈neighbors K l ∧ k∈neighbors K l := by
  obtain ⟨l,inc,uni⟩ := Configuration.HasLines.existsUnique_line (P:=Point K) (L:=Point K)
    ((number K).symm p) ((number K).symm k) (fun eq => ne ((number K).symm.injective eq))
  refine ⟨number K l,⟨(mem_neighbors K).mpr ?_,(mem_neighbors K).mpr ?_⟩,?_⟩
  · simpa only [Incident,Equiv.symm_apply_apply] using inc.1
  · simpa only [Incident,Equiv.symm_apply_apply] using inc.2
  · intro z hz
    apply (number K).symm.injective
    rw [Equiv.symm_apply_apply]
    exact uni _ ⟨(mem_neighbors K).mp hz.1,(mem_neighbors K).mp hz.2⟩

noncomputable def plane : Plane (orderSize K) (degree K+1) where
  line := neighbors K
  pencil := neighbors K
  incidence := fun p l => (mem_neighbors K).trans ((symmetric K p l).trans (mem_neighbors K).symm)
  degree := line_degree K
  dualDegree := line_degree K
  join := unique_line K
  meet := unique_line K

@[simp] theorem self_dual : (plane K).dual=plane K := rfl

open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm

theorem field_nested [DecidableRel (plane K).graph.Adj] (C : Circuit) (ao : IsAO2 (orderSize K+orderSize K) C)
    (truth : circuitFun _ C=graphFun (plane K).graph ∅) (large : 16≤degree K)
    (few : 256*Plane.nested (orderSize K) C≤256*degree K+(degree K).sqrt+1) :
    (degree K)^2*((degree K).sqrt+1)+1024*Plane.nested (orderSize K) C≤1024*C.size :=
  (plane K).canonical_square_root C ao truth rfl large few

theorem stable_field_nested [DecidableRel (plane K).graph.Adj] (stability : (plane K).PrimeStability)
    (C : Circuit) (ao : IsAO2 (orderSize K+orderSize K) C) (truth : circuitFun _ C=graphFun (plane K).graph ∅)
    (large : 128≤degree K) {g : ℕ} (gq : g≤degree K) (margin : 2*(Plane.nested (orderSize K) C+g)≤3*degree K) :
    degree K*g^2+36*Plane.nested (orderSize K) C≤36*C.size+81*(degree K)^2 :=
  (plane K).prime_nested_tradeoff stability (by simpa only [self_dual] using stability) C ao truth large gq margin

end PlaneAnchorCounting.GaloisPlane
