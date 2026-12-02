import PEqualNP.Research.DoubleReadIncidence
import PEqualNP.Outside.L_meta_2466

/-! # A stronger numerical bound on the plane read-two problem L-meta-1942

The numbered result has `Nq ≤ 100s`. Combining reverse transposition for both
single-read classes with the checked bound L-meta-2466 on the remaining edges
gives `N(q+3) ≤ 36s+2o+2`, hence `Nq ≤ 38s`. Here `o` counts the OR gates.
-/

namespace PlaneReadTwo
open PEqualNP CircuitLowerBounds MetaComplexity TopForm ReadK
open Finset PartialNeighborhoods WeightedCircuit ReverseLinearFlow ReverseLinearFlow.Layout
open scoped Classical

abbrev numbering (n t : ℕ) : Layout (n+t) n t := finSumFinEquiv.symm

@[simp] theorem point_number {n t : ℕ} (p : Fin n) : pointWire (numbering n t) p=p.val := rfl
@[simp] theorem line_number {n t : ℕ} (l : Fin t) : lineWire (numbering n t) l=n+l.val := rfl

theorem tag_number {n t i : ℕ} (bound : i < n+t) : tag (numbering n t) i=decide (n ≤ i) := by
  rcases cases_wire (numbering n t) bound with ⟨p,rfl⟩ | ⟨l,rfl⟩
  · rw [mask_point,point_number]; simp
  · rw [mask_line,line_number]; simp

theorem tag_off {n t i : ℕ} (bound : i < n+t) : (!(tag (numbering n t) i))=decide (i < n) := by
  rw [tag_number bound]; by_cases h : n ≤ i <;> simp_all

abbrev Model (N : ℕ) (I : Fin N → Fin N → Prop) [DecidableRel I] (C : Circuit) :=
  ∀ z : Fin (N+N) → Bool, circuitFun (N+N) C z=
    decide (∃ p l : Fin N, I p l ∧ z (Fin.castAdd N p)=true ∧ z (Fin.natAdd N l)=true)

theorem ordered_computes {N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I] (C : Circuit)
    (truth : Model N I C) : Computes (numbering N N) I C := by
  intro x y
  change circuitFun (N+N) C (assign (numbering N N) x y)=true ↔ _
  rw [truth,decide_eq_true_eq]
  apply exists_congr; intro p
  apply exists_congr; intro l
  exact Iff.of_eq (by rw [show Fin.castAdd N p=point (numbering N N) p from rfl,
    show Fin.natAdd N l=line (numbering N N) l from rfl,at_point,at_line])

variable {N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I] (C : Circuit)

def doubleSet := univ.filter (fun e : Fin N × Fin N => I e.1 e.2 ∧
  lineSingle C (N+N) (fun i => decide (N ≤ i)) e.1.val (N+e.2.val)=false ∧
  lineSingle C (N+N) (fun i => decide (i < N)) e.1.val (N+e.2.val)=false)

theorem residual_eq : Layout.residual (numbering N N) I C=doubleSet I C := by
  classical
  ext e
  obtain ⟨p,l⟩ := e
  have L := single_congr (m:=N+N) C (tag (numbering N N)) (fun i => decide (N ≤ i)) p.val (N+l.val)
    (fun i hi => tag_number hi)
  have P := single_congr (m:=N+N) C (fun i => !(tag (numbering N N) i)) (fun i => decide (i < N)) p.val (N+l.val)
    (fun i hi => tag_off hi)
  constructor
  · intro h
    obtain ⟨hi,hl,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_hood I).mp ((mem_fiber _ _ _).mp hi),L.symm.trans hl,P.symm.trans hp⟩
  · intro h
    obtain ⟨_,hi,hl,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_fiber _ _ _).mpr ((mem_hood I).mpr hi),L.trans hl,P.trans hp⟩

theorem plane_residual (q : ℕ) (qmin : 2≤q) (order : N=q^2+q+1)
    (degree : ∀ l, ((univ : Finset (Fin N)).filter (fun p => I p l)).card=q+1)
    (uniqueLine : ∀ p k : Fin N, p≠k → ∃! l, I p l ∧ I k l)
    (ao : IsAO2 (N+N) C) (truth : Model N I C) :
    N*(q+3) ≤ 2*(C.size+cost 0 C.gates)+2+(doubleSet I C).card := by
  classical
  have rs (l : Fin N) : (hood I l).card=q+1 := by
    have eq : hood I l=univ.filter (fun p => I p l) := by ext p; simp
    rw [eq]; exact degree l
  have nlarge : 1<N := by omega
  haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr nlarge
  have allp : contributing I=univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨k,diff⟩ := exists_ne p
    obtain ⟨l,hl,_⟩ := uniqueLine p k diff.symm
    simpa only [contributing,mem_filter,mem_univ,true_and] using (show ∃ l, I p l from ⟨l,hl.1⟩)
  have alll : contributing (flipRel I)=univ := by
    apply eq_univ_of_forall
    intro l
    have pos : 0<(hood I l).card := by rw [rs]; omega
    obtain ⟨p,hp⟩ := card_pos.mp pos
    simpa only [contributing,mem_filter,mem_univ,true_and] using (show ∃ p, flipRel I l p from ⟨p,(mem_hood I).mp hp⟩)
  have four : ∀ l k : Fin N, l≠k → (hood I l∩hood I k).card≤1 := by
    intro l k ne
    apply card_le_one.mpr
    intro a ha b hb
    by_contra diff
    obtain ⟨j,_,unq⟩ := uniqueLine a b diff
    simp only [mem_inter,mem_hood] at ha hb
    exact ne ((unq l ⟨ha.1,hb.1⟩).trans (unq k ⟨ha.2,hb.2⟩).symm)
  have line : Fin N := ⟨0,by omega⟩
  obtain ⟨p,edge⟩ := card_pos.mp (show 0<(hood I line).card by rw [rs]; omega)
  have cap := double_count (numbering N N) I C ao (ordered_computes I C truth) ⟨p,line,(mem_hood I).mp edge⟩ four
  rw [fiber_card,allp,alll,residual_eq] at cap
  simp only [rs,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at cap
  nlinarith

theorem read_two_refined (q : ℕ) (qmin : 2≤q) (order : N=q^2+q+1)
    (degree : ∀ l, ((univ : Finset (Fin N)).filter (fun p => I p l)).card=q+1)
    (uniqueLine : ∀ p k : Fin N, p≠k → ∃! l, I p l ∧ I k l)
    (ao : IsAO2 (N+N) C) (truth : Model N I C) (reads : IsReadK (N+N) C 2) :
    N*(q+3) ≤ 36*C.size+2*cost 0 C.gates+2 := by
  classical
  have dc := Outside.L_meta_2466 q N I C qmin order (fun l => by rw [Fintype.card_subtype]; exact degree l) uniqueLine ao truth reads
  rw [Fintype.card_subtype] at dc
  change (doubleSet I C).card≤34*C.size at dc
  have cap := plane_residual I C q qmin order degree uniqueLine ao truth
  omega

theorem read_two_38 (q : ℕ) (qmin : 2≤q) (order : N=q^2+q+1)
    (degree : ∀ l, ((univ : Finset (Fin N)).filter (fun p => I p l)).card=q+1)
    (uniqueLine : ∀ p k : Fin N, p≠k → ∃! l, I p l ∧ I k l)
    (ao : IsAO2 (N+N) C) (truth : Model N I C) (reads : IsReadK (N+N) C 2) : N*q≤38*C.size := by
  have bound := read_two_refined I C q qmin order degree uniqueLine ao truth reads
  have le : cost 0 C.gates≤C.size := by rw [cost_zero]; exact List.length_filter_le ..
  nlinarith

end PlaneReadTwo
