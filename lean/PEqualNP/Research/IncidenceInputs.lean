import PEqualNP.Research.PartialAdjointBound
import PEqualNP.Outside.L_meta_2464

/-! # Splitting terminals in the Boolean linear-parts recursion

An arbitrary input numbering covers both possible derivative directions, including
rectangular bipartite relations. The mask, singleton tests and gate equations use
the OpenGoat `linearParts` and `lineSingle` definitions.
-/

namespace ReverseLinearFlow
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm ReadK
open PEqualNP.Outside.L_meta_1943.Base
open Finset PartialNeighborhoods ProjectedGates
open scoped Classical

abbrev Layout (m n t : ℕ) := Fin m ≃ Fin n ⊕ Fin t

namespace Layout
variable {m n t : ℕ} (A : Layout m n t)

def point (p : Fin n) := A.symm (.inl p)
def line (l : Fin t) := A.symm (.inr l)

def lineWire : Fin t ↪ ℕ where
  toFun := fun l => (line A l).val
  inj' := fun _ _ h => Sum.inr.inj (A.symm.injective (Fin.ext h))

def pointWire : Fin n ↪ ℕ where
  toFun := fun p => (point A p).val
  inj' := fun _ _ h => Sum.inl.inj (A.symm.injective (Fin.ext h))

theorem apart (p : Fin n) (l : Fin t) : pointWire A p≠lineWire A l := by
  intro h
  have bad : Sum.inl p=(Sum.inr l : Fin n ⊕ Fin t) := A.symm.injective (Fin.ext h)
  contradiction

def assign (x : Fin n → Bool) (y : Fin t → Bool) (i : Fin m) := (A i).elim x y

def sigma (i : Fin m) : Option (Fin n) := (A i).elim some (fun _ => none)

def tag (i : ℕ) : Bool := if hi : i < m then (A ⟨i,hi⟩).isRight else false

@[simp] theorem at_point (x : Fin n → Bool) (y : Fin t → Bool) (p : Fin n) :
    assign A x y (point A p)=x p := by simp [assign,point]

@[simp] theorem at_line (x : Fin n → Bool) (y : Fin t → Bool) (l : Fin t) :
    assign A x y (line A l)=y l := by simp [assign,line]

theorem base_eq (x : Fin n → Bool) : loadVars (sigma A) x=assign A x (fun _ => false) := by
  funext i
  cases h : A i <;> simp [loadVars,sigma,assign,h]

theorem mask_point (p : Fin n) : tag A (pointWire A p)=false := by
  change tag A (point A p).val=false
  simp only [tag,difp (point A p).isLt,Fin.eta]
  simp [point]

theorem mask_line (l : Fin t) : tag A (lineWire A l)=true := by
  change tag A (line A l).val=true
  simp only [tag,difp (line A l).isLt,Fin.eta]
  simp [line]

theorem cases_wire {i : ℕ} (hi : i < m) : (∃ p, i=pointWire A p) ∨ (∃ l, i=lineWire A l) := by
  cases h : A ⟨i,hi⟩ with
  | inl p => exact Or.inl ⟨p,congrArg Fin.val ((Equiv.eq_symm_apply A).mpr h)⟩
  | inr l => exact Or.inr ⟨l,congrArg Fin.val ((Equiv.eq_symm_apply A).mpr h)⟩

theorem pair_list (p : Fin n) (l : Fin t) :
    (List.range m).map (fun i => i == pointWire A p || i == lineWire A l)=List.ofFn (assign A (one p) (one l)) := by
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi : i < m := by simpa using h
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rcases cases_wire A hi with ⟨p',eq⟩ | ⟨l',eq⟩
    · have norm : (⟨i,hi⟩ : Fin m)=point A p' := Fin.ext eq
      rw [norm,at_point,eq]
      apply Bool.eq_iff_iff.mpr
      simp [one,apart A p' l, (pointWire A).injective.eq_iff]
    · have norm : (⟨i,hi⟩ : Fin m)=line A l' := Fin.ext eq
      rw [norm,at_line,eq]
      apply Bool.eq_iff_iff.mpr
      simp [one,Ne.symm (apart A p l'), (lineWire A).injective.eq_iff]

noncomputable abbrev BM (C : Circuit) (ao : IsAO2 m C) := program C (fun g hg => ⟨ao.1 g hg,ao.2.2 g hg⟩) ao.2.1 (sigma A)
abbrev real (C : Circuit) (x : Fin n → Bool) (y : Fin t → Bool) (w : ℕ) := VV C (List.ofFn (assign A x y)) w

theorem base_read (C : Circuit) (ao : IsAO2 m C) (x : Fin n → Bool) (w : ℕ) :
    (BM A C ao).read x w=real A C x (fun _ => false) w := by
  change VV C (List.ofFn (loadVars (sigma A) x)) w=_
  rw [base_eq]

theorem real_input (C : Circuit) (x : Fin n → Bool) (y : Fin t → Bool) (i : Fin m) :
    real A C x y i.val=assign A x y i := by
  rw [real,VV_in C _ _ (by simpa using i.isLt),ofFn_getD,difp i.isLt]

theorem base_inputs (C : Circuit) (ao : IsAO2 m C) :
    ∀ w<(BM A C ao).inputs, Good n [] (Program.prior (BM A C ao) w) := by
  intro w hw
  have valid : w < m := hw
  rcases cases_wire A valid with ⟨p,rfl⟩ | ⟨l,rfl⟩
  · exact Or.inr (Or.inr ⟨p.val,by simp,fun x => by
      rw [XV_in n [] x p.val p.isLt]; change x p=(BM A C ao).read x (point A p).val
      rw [base_read,real_input,at_point]⟩)
  · exact Or.inl (by funext x; exact (base_read A C ao x _).trans ((real_input A C x _ (line A l)).trans (at_line ..)))

abbrev part (C : Circuit) (x : Fin n → Bool) (y : Fin t → Bool) (w : ℕ) :=
  Outside.L_meta_2464.lpv C.gates (tag A) (List.ofFn (assign A x y)) w

private theorem part_input (C : Circuit) (x : Fin n → Bool) (y : Fin t → Bool) (i : Fin m) :
    part A C x y i.val = if tag A i.val then (false,assign A x y i) else (assign A x y i,false) := by
  rw [part,Outside.L_meta_2464.lp_input _ _ _ _ (by simpa using i.isLt),ofFn_getD,difp i.isLt]

@[simp] theorem part_point (C : Circuit) (x : Fin n → Bool) (y : Fin t → Bool) (p : Fin n) :
    part A C x y (pointWire A p)=(x p,false) := by
  rw [show pointWire A p=(point A p).val from rfl,part_input,at_point]
  rw [show tag A (point A p).val=false from mask_point A p]; rfl

@[simp] theorem part_line (C : Circuit) (x : Fin n → Bool) (y : Fin t → Bool) (l : Fin t) :
    part A C x y (lineWire A l)=(false,y l) := by
  rw [show lineWire A l=(line A l).val from rfl,part_input,at_line]
  rw [show tag A (line A l).val=true from mask_line A l]; rfl

/-- The ordered case includes the two operand positions even when the wire numbers coincide. -/
theorem part_gate (C : Circuit) (ao : IsAO2 m C) (x : Fin n → Bool) (y : Fin t → Bool) {j : ℕ}
    (hj : j<C.gates.length) :
    let M := BM A C ao
    let a := part A C x y (M.left j)
    let b := part A C x y (M.right j)
    part A C x y (m+j) = if M.isOr j then (a.1 || b.1,a.2 || b.2)
      else (a.1 && b.1,(a.1 && b.2) || (a.2 && b.1)) := by
  let vals := List.ofFn (assign A x y)
  have len : vals.length=m := List.length_ofFn
  have active : ∀ i ∈ C.gates[j].inputs, i<vals.length+j := by
    intro i hi
    rw [len]
    apply ao.2.1 j hj i
    simpa [gateAt,hj] using hi
  have hv := Outside.L_meta_2464.lp_gate C.gates (tag A) vals j hj active
  rw [len] at hv
  obtain ⟨a,b,mul | add⟩ := gate_shape C (fun g h => ⟨ao.1 g h,ao.2.2 g h⟩) j hj
  · have hh : C.gates[j]=⟨GateOp.and,[a,b]⟩ := (by simpa [gateAt,hj] using mul)
    simpa [BM,program,mul,part,vals,hh,Outside.L_meta_2464.stL2] using hv
  · have hh : C.gates[j]=⟨GateOp.or,[a,b]⟩ := (by simpa [gateAt,hj] using add)
    simpa [BM,program,add,part,vals,hh,Outside.L_meta_2464.stL2] using hv

theorem first_part (C : Circuit) (ao : IsAO2 m C) (x : Fin n → Bool) (y : Fin t → Bool) (w : ℕ)
    (hw : w < m+C.gates.length) : (part A C x y w).1=(BM A C ao).read x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases input : w < m
    · rcases cases_wire A input with ⟨p,rfl⟩ | ⟨l,rfl⟩
      · rw [part_point,base_read]; change x p=real A C x _ (point A p).val; rw [real_input,at_point]
      · rw [part_line,base_read]; change false=real A C x _ (line A l).val; rw [real_input,at_line]
    · let j := w-m
      have eq : w=m+j := by dsimp [j]; omega
      have hj : j<C.gates.length := by omega
      let M := BM A C ao
      have earlier : M.left j < m+j ∧ M.right j < m+j := M.earlier j hj
      have a := ih (M.left j) (by omega) (by omega)
      have b := ih (M.right j) (by omega) (by omega)
      rw [eq,part_gate A C ao x y hj]
      rw [show (BM A C ao).read x (m+j)=_ from M.step j hj x]
      dsimp only [M] at a b
      cases op : (BM A C ao).isOr j <;> simp [M,op,a,b]

end Layout
end ReverseLinearFlow
