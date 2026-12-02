import PEqualNP.Research.SkewIncidenceBound

/-! # The cyclic projective plane in L-meta-972

The four residues form a cyclic (13,4,1) difference set. The finite checks below
identify the 52 entries printed in the problem. The gate bound comes from the
general transposition and C4-free incidence argument.
-/

namespace OrderThreeSkew
open PEqualNP CircuitLowerBounds PEqualNP.Outside.L_meta_1943
open Finset IncidenceStars

def incident (p l : Fin 13) : Prop :=
  (p.val+l.val)%13 ∈ ([0,1,3,9] : List ℕ)

instance (p l : Fin 13) : Decidable (incident p l) := by unfold incident; infer_instance

def neighbors (p : Fin 13) := univ.filter (incident p)

private theorem row_eq (p : Fin 13) : row incident p=neighbors p := by
  ext l
  simp [neighbors]

private theorem col_eq (l : Fin 13) : col incident l=neighbors l := by
  ext p
  simp [neighbors,incident,Nat.add_comm]

private theorem four_neighbors : ∀ p : Fin 13, (neighbors p).card=4 := by decide

private theorem one_intersection : ∀ p q : Fin 13, p≠q → (neighbors p ∩ neighbors q).card≤1 := by
  decide

theorem cyclic_lower (A : Paths.Network 13) (computes : Computes incident A) : 64≤A.circuit.size :=
  order_three incident A computes (fun p q h => by simpa [row_eq] using one_intersection p q h)
    (fun p => by rw [row_eq,four_neighbors]) (fun l => by rw [col_eq,four_neighbors])

/-- The literal edge table published with L-meta-972. -/
def edgeTable : List (ℕ × ℕ) :=
  [(0,13),(0,14),(0,16),(0,22),(1,13),(1,15),(1,21),(1,25),(2,14),(2,20),(2,24),(2,25),
   (3,13),(3,19),(3,23),(3,24),(4,18),(4,22),(4,23),(4,25),(5,17),(5,21),(5,22),(5,24),
   (6,16),(6,20),(6,21),(6,23),(7,15),(7,19),(7,20),(7,22),(8,14),(8,18),(8,19),(8,21),
   (9,13),(9,17),(9,18),(9,20),(10,16),(10,17),(10,19),(10,25),(11,15),(11,16),(11,18),(11,24),
   (12,14),(12,15),(12,17),(12,23)]

private theorem table_shape : ∀ u v : Fin 26, (u.val,v.val) ∈ edgeTable → u.val<13 ∧ 13≤v.val := by decide

private theorem table_iff : ∀ p l : Fin 13, (p.val,13+l.val) ∈ edgeTable ↔ incident p l := by decide

/-- The exact truth-function premise of L-meta-972, for a network with one-sided mixed ANDs. -/
theorem table_lower (A : Paths.Network 13)
    (truth : ∀ z : Fin 26 → Bool, A.circuit.eval (List.ofFn z)=true ↔
      ∃ u v : Fin 26, (u.val,v.val)∈edgeTable ∧ z u=true ∧ z v=true) : 64≤A.circuit.size := by
  apply cyclic_lower A
  intro x y
  change A.circuit.eval (List.ofFn (Fin.append x y))=true ↔ _
  rw [truth]
  constructor
  · rintro ⟨u,v,h,on,off⟩
    obtain ⟨pu,lv⟩ := table_shape u v h
    let p : Fin 13 := ⟨u.val,pu⟩
    let l : Fin 13 := ⟨v.val-13,by omega⟩
    have eu : u=Fin.castAdd 13 p := Fin.ext rfl
    have ev : v=Fin.natAdd 13 l := by apply Fin.ext; change v.val=13+(v.val-13); omega
    rw [eu,ev] at h
    rw [eu] at on
    rw [ev] at off
    exact ⟨p,l,(table_iff p l).mp h,by simpa only [Fin.append_left] using on,by simpa only [Fin.append_right] using off⟩
  · rintro ⟨p,l,h,on,off⟩
    exact ⟨Fin.castAdd 13 p,Fin.natAdd 13 l,(table_iff p l).mpr h,by simpa only [Fin.append_left] using on,by simpa only [Fin.append_right] using off⟩

end OrderThreeSkew
