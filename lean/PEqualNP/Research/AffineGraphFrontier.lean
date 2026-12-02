import PEqualNP.Research.QuadraticFrontier
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# The general OpenGoat conjecture covers affine incidence graphs

Keep the nonvertical lines over a finite field of order q. The resulting graph
has 2q^2 vertices, q^3 edges, and a matching saturating the q^2 points.
The conclusion of this module is conditional on L-meta-18886.
-/

namespace AffineGraphFrontier
open Finset PEqualNP MetaComplexity TopForm QuadraticFrontier

variable {F : Type*} [Field F]
abbrev Pair (F : Type*) := F × F
abbrev Vertex (F : Type*) := Pair F ⊕ Pair F

def Incident (p l : Pair F) : Prop := p.2 = l.1*p.1+l.2

def graph (F : Type*) [Field F] : SimpleGraph (Vertex F) where
  Adj
    | .inl p, .inr l => Incident p l
    | .inr l, .inl p => Incident p l
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> simp⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

/-- Two distinct points and two distinct affine lines cannot form a rectangle. -/
theorem incidence_rectangle {p q l m : Pair F} (pl : Incident p l) (pm : Incident p m)
    (ql : Incident q l) (qm : Incident q m) : p=q ∨ l=m := by
  unfold Incident at *
  by_cases eq : p.1=q.1
  · exact Or.inl (Prod.ext eq (by rw [pl,ql,eq]))
  · have prod : (l.1-m.1)*(p.1-q.1) = 0 := by linear_combination -pl+pm+ql-qm
    have slopes := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr eq))
    exact Or.inr (Prod.ext slopes (by linear_combination -pl+pm-(p.1)*slopes))

private theorem common_unique {a b l m : Vertex F} (ne : a ≠ b)
    (al : (graph F).Adj a l) (bl : (graph F).Adj b l)
    (am : (graph F).Adj a m) (bm : (graph F).Adj b m) : l=m := by
  cases a <;> cases b <;> cases l <;> cases m <;>
    simp only [graph,Sum.inl.injEq,Sum.inr.injEq] at * <;> try contradiction
  · exact (incidence_rectangle al am bl bm).resolve_left (fun h => ne (congrArg Sum.inl h))
  · exact (incidence_rectangle al bl am bm).resolve_right (fun h => ne (congrArg Sum.inr h))

variable {n : ℕ} (e : Vertex F ≃ Fin n)

/-- Relabel the explicit family by the desk's inputs. -/
def onFin : SimpleGraph (Fin n) := (graph F).comap e.symm

open scoped Classical in
theorem noFour : NoFourCycle (onFin e) := by
  intro a b ne
  apply card_le_one.mpr
  intro l hl m hm
  obtain ⟨al,bl⟩ := (mem_filter.mp hl).2
  obtain ⟨am,bm⟩ := (mem_filter.mp hm).2
  exact e.symm.injective (common_unique (fun h => ne (e.symm.injective h)) al bl am bm)

private def line (p : Pair F) (a : F) : Pair F := (a,p.2-a*p.1)

private theorem line_inc (p : Pair F) (a : F) : Incident p (line p a) := by
  simp [line,Incident]

private theorem edge_at (p : Pair F) (a : F) :
    (onFin e).Adj (e (.inl p)) (e (.inr (line p a))) := by
  simpa [onFin,graph] using line_inc p a

variable [Fintype F]

open scoped Classical in
theorem edge_count : (onFin e).edgeFinset.card = (Fintype.card F)^3 := by
  classical
  let encode (u : Pair F × F) : ↥(onFin e).edgeFinset :=
    ⟨s(e (.inl u.1),e (.inr (line u.1 u.2))),SimpleGraph.mem_edgeFinset.mpr (edge_at e _ _)⟩
  have inj : Function.Injective encode := by
    intro u v eq
    have val := congrArg Subtype.val eq
    change s(e (.inl u.1),e (.inr (line u.1 u.2))) =
      s(e (.inl v.1),e (.inr (line v.1 v.2))) at val
    rcases Sym2.eq_iff.mp val with straight | flip
    · have points := Sum.inl.inj (e.injective straight.1)
      have lines := Sum.inr.inj (e.injective straight.2)
      exact Prod.ext points (congrArg Prod.fst lines)
    · exact (Sum.inl_ne_inr (e.injective flip.1)).elim
  have surj : Function.Surjective encode := by
    rintro ⟨edge,mem⟩
    induction edge using Sym2.ind with
    | _ a b =>
      have adj := SimpleGraph.mem_edgeFinset.mp mem
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      cases a with
      | inl p =>
        cases b with
        | inl q => simp [onFin,graph] at adj
        | inr l =>
          have inc : Incident p l := by simpa [onFin,graph] using adj
          have equal : line p l.1 = l := Prod.ext rfl (by simp [line,Incident] at *; linear_combination inc)
          exact ⟨(p,l.1),Subtype.ext (by simp [encode,equal])⟩
      | inr l =>
        cases b with
        | inr m => simp [onFin,graph] at adj
        | inl p =>
          have inc : Incident p l := by simpa [onFin,graph] using adj
          have equal : line p l.1 = l := Prod.ext rfl (by simp [line,Incident] at *; linear_combination inc)
          exact ⟨(p,l.1),Subtype.ext (by simp only [encode,equal]; exact Sym2.eq_swap)⟩
  have size := Fintype.card_congr (Equiv.ofBijective encode ⟨inj,surj⟩)
  have counted : ((onFin e).edgeFinset).card = (Fintype.card F)^3 := by
    simpa only [Fintype.card_coe,Pair,Fintype.card_prod,pow_succ,pow_zero,one_mul] using size.symm
  exact counted

/-- Match each point to the unique line through it whose slope equals its first
coordinate. The slope and intercept recover that point. -/
theorem cover_lower (T : Finset (Fin n)) (cov : CoverPromise.IsVertexCover (onFin e) T) :
    (Fintype.card F)^2 ≤ T.card := by
  classical
  let pick (p : Pair F) : ↥T :=
    if yes : e (.inl p) ∈ T then ⟨e (.inl p),yes⟩ else
      ⟨e (.inr (line p p.1)),(cov _ _ (edge_at e p p.1)).resolve_left yes⟩
  have inj : Function.Injective pick := by
    intro p q eq
    have val := congrArg Subtype.val eq
    simp only [pick] at val
    split_ifs at val with hp hq hq
    · exact Sum.inl.inj (e.injective val)
    · exact (Sum.inl_ne_inr (e.injective val)).elim
    · exact (Sum.inr_ne_inl (e.injective val)).elim
    · have lines := Sum.inr.inj (e.injective val)
      have x : p.1=q.1 := by simpa only [line] using (congrArg (fun l : Pair F => l.1) lines)
      have y := congrArg Prod.snd lines
      simp only [line,x] at y
      exact Prod.ext x (sub_left_inj.mp y)
  simpa [Pair,pow_two] using Fintype.card_le_of_injective pick inj

open scoped Classical in
/-- A superlinear lower bound for an explicit quadratic Boolean function
follows from an affirmative answer to the general desk conjecture. -/
theorem conditional_affine (hyp : Conjecture) (C : CircuitLowerBounds.Circuit) (ao : IsAO2 n C)
    (computes : circuitFun n C = NestedCover.graphFun (onFin e) ∅) :
    (Fintype.card F)^3 + (Fintype.card F)^2 ≤ C.size + 1 := by
  classical
  have edge : (onFin e).edgeFinset.Nonempty := ⟨s(e (.inl (0,0)),e (.inr (line (0,0) 0))),SimpleGraph.mem_edgeFinset.mpr (edge_at e (0,0) 0)⟩
  obtain ⟨T,cov,bound⟩ := circuit_lower (onFin e) C hyp (noFour e) edge ao computes
  rw [edge_count] at bound
  exact (Nat.add_le_add_left (cover_lower e T cov) _).trans bound

end AffineGraphFrontier
