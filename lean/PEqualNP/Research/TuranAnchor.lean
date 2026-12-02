module

public import Mathlib

/-! # A single anchor edge forces a compatible transversal

There is one part for each ordinary slot, and one additional part of the
same size. Its only internal present edge joins two distinguished anchors.
A clique exceeding the number of parts must use both anchors. One of them
enforces which normal states are legal.
-/

public section

namespace TuranAnchor
open Finset SimpleGraph
open scoped Classical
variable {I Q : Type*}
abbrev Vertex (I Q : Type*) := (I × Q) ⊕ Q
variable (a b : Q) (ne : a≠b)
variable (allowed : I × Q → Prop) (edge : I × Q → I × Q → Prop)
variable (sym : ∀ x y, edge x y → edge y x)

@[expose] def links : Vertex I Q → Vertex I Q → Prop
  | .inl x,.inl y => x.1≠y.1 ∧ edge x y
  | .inl x,.inr z => z≠a ∨ allowed x
  | .inr z,.inl x => z≠a ∨ allowed x
  | .inr z,.inr w => (z=a ∧ w=b) ∨ (z=b ∧ w=a)

@[expose] def graph : SimpleGraph (Vertex I Q) where
  Adj := links a b allowed edge
  symm := ⟨by
    rintro (x|z) (y|w) h
    · exact ⟨h.1.symm,sym _ _ h.2⟩
    · exact h
    · exact h
    · exact h.elim (fun p => Or.inr ⟨p.2,p.1⟩) (fun p => Or.inl ⟨p.2,p.1⟩)⟩
  loopless := ⟨by
    rintro (x|z) h
    · exact h.1 rfl
    · exact h.elim (fun p => ne (p.1.symm.trans p.2)) (fun p => ne (p.2.symm.trans p.1))⟩

noncomputable def key (b : Q) : Vertex I Q → I ⊕ Bool
  | .inl x => .inl x.1
  | .inr z => .inr (decide (z=b))

theorem key_inj {S : Finset (Vertex I Q)}
    (cl : (graph a b ne allowed edge sym).IsClique (S : Set (Vertex I Q))) :
    Set.InjOn (key b) (S : Set (Vertex I Q)) := by
  rintro (x|z) hx (y|w) hy eq
  · by_contra diff
    exact (cl hx hy diff).1 (Sum.inl.inj eq)
  · cases eq
  · cases eq
  · by_contra diff
    obtain bothEnds := cl hx hy diff
    change (z=a ∧ w=b) ∨ (z=b ∧ w=a) at bothEnds
    rcases bothEnds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [key,ne] at eq

variable [Fintype I]
theorem saturation :
    (∃ S : Finset (Vertex I Q), S.card=Fintype.card I+2 ∧
      (graph a b ne allowed edge sym).IsClique (S : Set (Vertex I Q))) ↔
    ∃ f : I → Q, (∀ i, allowed (i,f i)) ∧ ∀ i j, i≠j → edge (i,f i) (j,f j) := by
  classical
  constructor
  · rintro ⟨S,size,cl⟩
    have full : S.image (key b)=univ := eq_univ_of_card _ (by
      rw [card_image_of_injOn (key_inj a b ne allowed edge sym cl),size,Fintype.card_sum]
      simp)
    have anyKey (z : I ⊕ Bool) : ∃ v∈S, key b v=z :=
      mem_image.mp (full.symm ▸ mem_univ z)
    have both (e : Bool) : ∃ z : Q, Sum.inr z∈S ∧ decide (z=b)=e := by
      obtain ⟨(v|z),mem,eq⟩ := anyKey (.inr e)
      · cases eq
      · exact ⟨z,mem,Sum.inr.inj eq⟩
    obtain ⟨z,zs,zb⟩ := both false
    obtain ⟨w,ws,wb⟩ := both true
    have w' : w=b := of_decide_eq_true wb
    subst w
    have zne : z≠b := of_decide_eq_false zb
    have pair := cl zs ws (fun e => zne (Sum.inr.inj e))
    have za : z=a := pair.elim And.left (fun p => (zne p.1).elim)
    subst z
    have norms (i : I) : ∃ y : Q, Sum.inl (i,y)∈S := by
      obtain ⟨(⟨j,y⟩|t),mem,eq⟩ := anyKey (.inl i)
      · have ji : j=i := Sum.inl.inj eq
        subst j; exact ⟨y,mem⟩
      · cases eq
    choose f hf using norms
    refine ⟨f,fun i => ?_,fun i j diff => ?_⟩
    · exact (cl (hf i) zs (by simp)).resolve_left (fun h => h rfl)
    · exact (cl (hf i) (hf j) (fun e => diff (congrArg Prod.fst (Sum.inl.inj e)))).2
  · rintro ⟨f,valid,edges⟩
    let pick : I ⊕ Bool → Vertex I Q :=
      Sum.elim (fun i => .inl (i,f i)) (fun v => .inr (if v then b else a))
    have back (u : I ⊕ Bool) : key b (pick u)=u := by
      rcases u with i|(_|_) <;> simp [pick,key,ne]
    have inj : Function.Injective pick := fun u v eq =>
      (back u).symm.trans ((congrArg (key b) eq).trans (back v))
    refine ⟨univ.image pick,by simp [card_image_of_injective _ inj],?_⟩
    intro x hx y hy different
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rcases i with i|i <;> rcases j with j|j
    · have ij : i≠j := fun eq => different (eq ▸ rfl)
      exact ⟨ij,edges i j ij⟩
    · cases j <;> exact Or.inr (valid i)
    · cases i <;> exact Or.inr (valid j)
    · cases i <;> cases j <;> simp_all [pick,graph,links,ne]

section Clique
variable {W D : Type*} (G : SimpleGraph W) [Fintype W] [DecidableEq W]

def original (x : I × (W ⊕ D)) := ∃ w, x.2=Sum.inl w
def compatibility (x y : I × (W ⊕ D)) : Prop :=
  match x.2,y.2 with
  | .inl u,.inl v => G.Adj u v
  | _,_ => True

theorem compatibility_sym (x y : I × (W ⊕ D)) :
    compatibility G x y → compatibility G y x := by
  obtain ⟨i,u⟩ := x; obtain ⟨j,v⟩ := y
  cases u <;> cases v <;> simp [compatibility,G.adj_comm]

theorem clique_projection (a b : W ⊕ D) (ne : a≠b) :
    (∃ S : Finset (Vertex I (W ⊕ D)), S.card=Fintype.card I+2 ∧
      (graph a b ne original (compatibility G) (compatibility_sym (I := I) (D := D) G)).IsClique (S : Set (Vertex I (W ⊕ D)))) ↔
      ∃ K : Finset W, K.card=Fintype.card I ∧ G.IsClique (K : Set W) := by
  classical
  rw [saturation]
  constructor
  · rintro ⟨f,ok,hit⟩
    choose g hg using ok
    have pair (i j : I) (dif : i≠j) : G.Adj (g i) (g j) := by
      have h := hit i j dif
      change ∀ t, f t=Sum.inl (g t) at hg
      simpa [compatibility,hg] using h
    have inj : Function.Injective g := fun i j eq => by
      by_contra ne'; exact (pair i j ne').ne eq
    refine ⟨univ.image g,by simp [card_image_of_injective _ inj],?_⟩
    intro u hu v hv ne'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact pair i j (fun h => ne' (congrArg g h))
  · rintro ⟨K,len,cl⟩
    let e : I ≃ ↥K := Fintype.equivOfCardEq (by simpa using len.symm)
    refine ⟨fun i => .inl (e i).val,fun i => ⟨_,rfl⟩,fun i j ij => ?_⟩
    exact cl (e i).2 (e j).2 (fun eq => ij (e.injective (Subtype.ext eq)))

end Clique
end TuranAnchor
