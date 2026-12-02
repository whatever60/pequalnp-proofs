import PEqualNP.Research.IncidenceStars

/-!
# Mixed products give a biclique cover

For an incident pair (p,l), move the point input from p alone to all points outside
the neighborhood of l. An enabled path from a line frontier must stop. Each guard
that stops is a point-only operand, giving a rectangle indexed by that mixed AND.
-/

namespace IncidenceStars
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943 PEqualNP.Outside.L_meta_1943.Base
open PartialNeighborhoods ProjectedGates Finset
open scoped Classical

variable {N : ℕ} (I : Fin N → Fin N → Prop) (A : Paths.Network N)

noncomputable def mixedAnds := (range A.circuit.gates.length).filter (fun j =>
  (gateAt A.circuit j).op=GateOp.and ∧ A.mixed (N+N+j))

noncomputable def factor (j : ℕ) :=
  let g := gateAt A.circuit j
  if dL N A.circuit (g.inputs.getD 0 0)=0 then g.inputs.getD 0 0 else g.inputs.getD 1 0

noncomputable abbrev factorValue (j : ℕ) (x : Fin N → Bool) := E N A.circuit x (fun _ => false) (factor A j)

theorem factor_eq {j a b s u : ℕ} (eq : gateAt A.circuit j=⟨.and,[a,b]⟩)
    (zero : dL N A.circuit s=0) (pos : 0<dL N A.circuit u)
    (shape : (s=a ∧ u=b) ∨ (s=b ∧ u=a)) : factor A j=s := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [factor,eq,List.getD_cons_zero,List.getD_cons_succ,zero,ite_true]
  · simp only [factor,eq,List.getD_cons_zero,List.getD_cons_succ,show dL N A.circuit u≠0 by omega,ite_false]

theorem ends_positive {x : Fin N → Bool} {h u : ℕ} (start : 0<dL N A.circuit h) (path : A.Path 0 x h u) :
    0<dL N A.circuit u := by
  rcases path.cases_tail with eq | ⟨v,_,⟨_,_,_,_,mixed,_,_⟩⟩
  · exact eq ▸ start
  · exact mixed.2

theorem compare_paths (x z : Fin N → Bool) {h v : ℕ} (start : 0<dL N A.circuit h)
    (path : A.Path 0 x h v) : A.Path 0 z h v ∨
      ∃ j∈mixedAnds A, factorValue A j x=true ∧ factorValue A j z=false := by
  induction path with
  | refl => exact Or.inl .refl
  | @tail u v path st ih =>
    rcases ih with survives | witness
    swap
    · exact Or.inr witness
    obtain ⟨j,hj,hk,eq,mix,mem,ok⟩ := st
    have mixed : A.mixed (Paths.Network.wire (N:=N) j) := by rw [←eq]; exact mix
    obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary j hj
    · obtain ⟨s,l,zero,pos,shape⟩ := A.and_operands hj mixed mul
      have alive := ends_positive A start path
      have child : u=l := by
        simp only [mul,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases mem with rfl | rfl <;> first | rfl | omega
      subst u
      have ne : s≠l := fun e => by rw [e] at zero; omega
      have factorAt := factor_eq A mul zero pos shape
      have yes := (A.and_guard x mul ne shape).mp ok
      cases fz : E N A.circuit z (fun _ => false) s with
      | true =>
        exact Or.inl (survives.tail ⟨j,hj,hk,eq,mix,mem,(A.and_guard z mul ne shape).mpr fz⟩)
      | false =>
        exact Or.inr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,by simp [mul],mixed⟩,
          by simpa only [factorValue,factorAt] using yes,by simpa only [factorValue,factorAt] using fz⟩
    · exact Or.inl (survives.tail ⟨j,hj,hk,eq,mix,mem,Or.inl (by simp [add])⟩)

noncomputable def positivePoints (j : ℕ) := univ.filter (fun p => factorValue A j (one p)=true)
noncomputable def rejectingLines (j : ℕ) := univ.filter (fun l => factorValue A j (outside (col I l))=false)

theorem factor_mono (j : ℕ) (x z : Fin N → Bool) (ord : x≤z)
    (on : factorValue A j x=true) : factorValue A j z=true := by
  let σ := Fin.append some (fun _ : Fin N => (none : Option (Fin N)))
  let B := program A.circuit A.binary A.back σ
  have load (y : Fin N → Bool) : loadVars σ y = Fin.append y (fun _ => false) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [loadVars,σ,Fin.append_left,Option.map_some,Option.getD_some]
    · simp only [loadVars,σ,Fin.append_right,Option.map_none,Option.getD_none]
  have ev (y : Fin N → Bool) : B.read y (factor A j)=factorValue A j y := by
    simp only [B,program,ProjectedGates.read,load,VV,factorValue,E]
  exact (ev z).symm.trans (B.mono x z ord _ ((ev x).trans on))

/-- All pairs certified by the same product are genuine incidences. -/
theorem factor_rectangle (j : ℕ) {p l : Fin N} (pos : p∈positivePoints A j) (off : l∈rejectingLines I A j) :
    I p l := by
  by_contra no
  have ord : one p ≤ outside (col I l) := by
    intro u
    by_cases eq : u=p
    · subst u
      simp [one,outside,no]
    · simp [one,eq]
  have yes := factor_mono A j _ _ ord (mem_filter.mp pos).2
  exact Bool.noConfusion (yes.symm.trans (mem_filter.mp off).2)

theorem products_cover (computes : Computes I A) (out : A.mixed A.circuit.output) {p l : Fin N}
    (edge : I p l) : ∃ j∈mixedAnds A, p∈positivePoints A j ∧ l∈rejectingLines I A j := by
  obtain ⟨h,term,px,ly⟩ := cover_pair I A computes out edge
  have fr := (term_info A term).1
  have coef : A.coeff 0 h (one p)=true := (mem_filter.mp px).2
  have path := (of_decide_eq_true coef).2
  rcases compare_paths A (one p) (outside (col I l)) fr.2.1 path with all | ⟨j,hj,yes,off⟩
  · have zero := point_silent I A computes out fr ly
    have one : A.coeff 0 h (outside (col I l))=true := decide_eq_true ⟨fr.2.1,all⟩
    rw [zero] at one
    contradiction
  · exact ⟨j,hj,mem_filter.mpr ⟨mem_univ _,yes⟩,mem_filter.mpr ⟨mem_univ _,off⟩⟩

theorem vertex_cover (computes : Computes I A) (out : A.mixed A.circuit.output) (four : FourFree I) :
    ∃ P L : Finset (Fin N), (∀ p l, I p l → p∈P ∨ l∈L) ∧ P.card+L.card≤(mixedAnds A).card := by
  classical
  let S := (mixedAnds A).filter (fun j => (positivePoints A j).card≤1)
  let T := mixedAnds A \ S
  have left (j : ℕ) (hj : j∈S) : (positivePoints A j).card≤1 := (mem_filter.mp hj).2
  have right (j : ℕ) (hj : j∈T) : (rejectingLines I A j).card≤1 := by
    obtain ⟨jm,no⟩ := mem_sdiff.mp hj
    have two : 1<(positivePoints A j).card := by
      by_contra small
      exact no (mem_filter.mpr ⟨jm,by omega⟩)
    obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp two
    have sub : rejectingLines I A j ⊆ row I p ∩ row I q := fun l hl => mem_inter.mpr
      ⟨(mem_row I).mpr (factor_rectangle I A j hp hl),(mem_row I).mpr (factor_rectangle I A j hq hl)⟩
    exact (card_le_card sub).trans (four p q diff)
  have lcost : (S.biUnion (positivePoints A)).card≤S.card := calc
    _ ≤ ∑ j∈S, (positivePoints A j).card := card_biUnion_le
    _ ≤ ∑ _j∈S, 1 := sum_le_sum left
    _ = _ := by simp
  have rcost : (T.biUnion (rejectingLines I A)).card≤T.card := calc
    _ ≤ ∑ j∈T, (rejectingLines I A j).card := card_biUnion_le
    _ ≤ ∑ _j∈T, 1 := sum_le_sum right
    _ = _ := by simp
  have sum : T.card+S.card=(mixedAnds A).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  refine ⟨_,_,?_,show (S.biUnion (positivePoints A)).card+(T.biUnion (rejectingLines I A)).card≤_ by omega⟩
  intro p l edge
  obtain ⟨j,hj,pos,off⟩ := products_cover I A computes out edge
  by_cases letter : j∈S
  · exact Or.inl (mem_biUnion.mpr ⟨j,letter,pos⟩)
  · exact Or.inr (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,letter⟩,off⟩)

end IncidenceStars
