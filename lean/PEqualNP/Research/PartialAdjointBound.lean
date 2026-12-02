import PEqualNP.Research.LinearizeCircuit

/-! # Counting single-read incidences by reverse linearization

Each terminal line has a reference neighborhood. An adjoint which accepts a
singleton is silent on the complement of its reference neighborhood. For
pairwise almost-disjoint neighborhoods the output OR charges are disjoint.
The input terminals used in the circuit cancel against the reverse-pass cost.
-/

namespace ReverseLinearFlow
open PEqualNP CircuitLowerBounds PEqualNP.Outside.L_meta_1943.Base
open Finset WeightedCircuit PartialNeighborhoods ProjectedGates WireCounting
open scoped Classical

variable {n t : ℕ} (M : PartialNeighborhoods.Program (Fin n))

/-- These three certificates use respectively completeness of the linear term,
soundness on a single terminal, and ordinary syntactic dependence. -/
structure Tests (out : ℕ) (L : Fin t ↪ ℕ) (U Q : Fin t → Finset (Fin n)) (extra : Finset ℕ) : Prop where
  apart : ∀ l, L l ∉ extra
  single : ∀ l p, p∈Q l → ∃ D : ℕ → Prop, D out ∧ (∀ w < M.inputs, D w → w=L l) ∧
    ∀ j<M.gates, D (M.inputs+j) → (Program.flow M).summands (one p) D j
  silent : ∀ l, ∃ D : ℕ → Prop, ¬D out ∧ D (L l) ∧
    ∀ j<M.gates, (Program.flow M).summands (outside (U l)) D j → D (M.inputs+j)
  used : ∀ w∈extra, ∃ D : ℕ → Prop, D out ∧ (∀ i < M.inputs, D i → i=w) ∧
    ∀ j<M.gates, D (M.inputs+j) → D (M.left j) ∨ D (M.right j)

theorem count_single (out : ℕ) (valid : out < M.inputs+M.gates)
    (src : ∀ w<M.inputs, Good n [] (Program.prior M w))
    (L : Fin t ↪ ℕ) (U Q : Fin t → Finset (Fin n)) (extra : Finset ℕ)
    (h : Tests M out L U Q extra) (four : ∀ l k, l≠k → (U l∩U k).card≤1) :
    (∑ l, (Q l).card)+extra.card ≤ M.gates+Program.forwardCost M M.gates+1 := by
  classical
  obtain ⟨G,T,wf,rep,ends,prop,costs⟩ := Program.linearize M out valid src
  let B := univ.filter (fun l => (Q l).Nonempty)
  have positive (l : Fin t) (p : Fin n) (hp : p∈Q l) : L l∈T.keys ∧ T.value (L l) (one p)=true := by
    obtain ⟨D,root,atend,down⟩ := h.single l p hp
    obtain ⟨w,hw,pos,hit⟩ := prop.down (one p) D down ((Flow.seed_active ..).mpr root)
    have eq := atend w (ends w hw) hit
    exact eq ▸ And.intro hw pos
  have quiet (l : Fin t) (on : L l∈T.keys) : T.value (L l) (outside (U l))=false := by
    obtain ⟨D,no,line,up⟩ := h.silent l
    by_contra fail
    exact no ((Flow.seed_active ..).mp (prop.up _ D up ⟨_,on,Bool.eq_true_of_not_eq_false fail,line⟩))
  have used : extra ⊆ T.keys := by
    intro w hw
    obtain ⟨D,root,atend,transfer⟩ := h.used w hw
    obtain ⟨i,hi,hit⟩ := prop.wired D transfer ⟨out,by simp [Flow.seed],root⟩
    exact atend i (ends i hi) hit ▸ hi
  have linc : B.image L ⊆ T.keys := by
    intro w hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    obtain ⟨p,hp⟩ := (mem_filter.mp hl).2
    exact (positive l p hp).1
  have disj : Disjoint (B.image L) extra := by
    apply disjoint_left.mpr
    intro w hw old
    obtain ⟨l,_,rfl⟩ := mem_image.mp hw
    exact h.apart l old
  have budgets := card_le_card (union_subset linc used)
  rw [card_union_of_disjoint disj,card_image_of_injective _ L.injective] at budgets
  have repr (l : Fin t) (hl : l∈B) : Has n G (T.value (L l)) := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hl).2
    have ⟨live,pos⟩ := positive l p hp
    rcases rep _ live with zero | unit | physical
    · simp [zero] at pos
    · have no := quiet l live
      simp [unit] at no
    · exact physical
  let w (l : Fin t) := if hl : l∈B then (repr l hl).choose else 0
  have spec (l : Fin t) (hl : l∈B) : w l<n+G.length ∧ ∀ x, XV n G x (w l)=T.value (L l) x := by
    simpa only [w,difp hl] using (repr l hl).choose_spec
  let Gc : Circuit := ⟨G,0⟩
  let X := program Gc wf.1 wf.2 (fun a : Fin n => some a)
  have same (x : Fin n → Bool) (i : ℕ) : X.read x i=XV n G x i := by
    change VV Gc (List.ofFn (loadVars (fun a : Fin n => some a) x)) i=_
    rw [load_id]
  have estimate :=  X.family_count B U (fun l => {w l}) (fun _ => True) (by simp)
    (fun l _ k _ ne => four l k ne) (by
      intro l hl j hj
      have eq : j=w l := mem_singleton.mp hj
      subst j
      obtain ⟨p,hp⟩ := (mem_filter.mp hl).2
      refine ⟨(spec l hl).1,trivial,?_⟩
      unfold PartialNeighborhoods.Program.silent
      rw [same,(spec l hl).2]
      exact quiet l (positive l p hp).1)
  have cover (l : Fin t) (hl : l∈B) : Q l ⊆ totalLabels X.singles {w l} := by
    intro p hp
    simp only [totalLabels,singleton_biUnion,X.mem_singles,same,(spec l hl).2]
    exact (positive l p hp).2
  have sub := sum_le_sum (fun l hl => card_le_card (cover l hl))
  have all : (∑ l, (Q l).card)=∑ l∈B, (Q l).card := by
    apply (sum_subset (subset_univ B) ?_).symm
    intro l _ no
    have empty : ¬(Q l).Nonempty := fun yes => no (mem_filter.mpr ⟨mem_univ _,yes⟩)
    simp [not_nonempty_iff_eq_empty.mp empty]
  have count : (X.orGates (fun _ => True)).card=cost 0 G := or_count Gc wf.1 wf.2 _
  simp only [card_singleton,sum_const,smul_eq_mul,mul_one,count] at estimate
  have qBound : (∑ l∈B, (Q l).card) ≤ B.card+cost 0 G := sub.trans estimate
  calc
    _ = (∑ l∈B, (Q l).card)+extra.card := congrArg (·+extra.card) all
    _ ≤ (B.card+cost 0 G)+extra.card := Nat.add_le_add_right qBound _
    _ ≤ cost 0 G+T.keys.card := by omega
    _ ≤ _ := costs.trans (by omega)

end ReverseLinearFlow
