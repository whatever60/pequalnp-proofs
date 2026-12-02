import PEqualNP.Research.IncidenceStars

/-! # The exact OR lower bound for one-sided mixed products on a C4-free incidence relation -/

namespace IncidenceStars
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943 PEqualNP.Outside.L_meta_1943.Base
open PartialNeighborhoods ProjectedGates WeightedCircuit WireCounting Finset
open scoped Classical

variable {N : ℕ} (I : Fin N → Fin N → Prop) (A : Paths.Network N)

private theorem count_assigned {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (labels : ℕ → Finset ι) (unique : ∀ h∈S, (labels h).card≤1) :
    ∑ p : ι, (S.filter fun h => p∈labels h).card ≤ S.card := by
  classical
  let group (p : ι) := S.filter (fun h => p∈labels h)
  have sub : univ.biUnion group ⊆ S := fun h hh => by
    obtain ⟨p,_,inside⟩ := mem_biUnion.mp hh
    exact (mem_filter.mp inside).1
  have cap := card_le_card sub
  rw [card_biUnion] at cap
  · exact cap
  · intro p _ q _ diff
    apply disjoint_left.mpr
    intro h hp hq
    obtain ⟨hs,x⟩ := mem_filter.mp hp
    exact diff (card_le_one.mp (unique h hs) p x q (mem_filter.mp hq).2)

theorem incidence_or_count (computes : Computes I A) (out : A.mixed A.circuit.output) (four : FourFree I) :
    (edges I).card ≤ cost 0 A.circuit.gates+1 := by
  classical
  obtain ⟨G,wf,cap,_,built⟩ := A.frontier_or_budget
  let X := program (⟨G,0⟩ : Circuit) wf.1 wf.2 (fun j : Fin N => some j)
  let Y := lineProgram A
  let T := terms A
  let P := T.filter (fun h => (points A h).card≤1)
  let L := T \ P
  let pg (p : Fin N) := P.filter (fun h => p∈points A h)
  let lg (l : Fin N) := L.filter (fun h => l∈lines A h)
  let pick (h : ℕ) := if ht : h∈T then Classical.choose (physical I A computes out built ht) else 0
  have choice {h : ℕ} (ht : h∈T) :
      pick h<N+G.length ∧ ∀ x, X.read x (pick h)=A.coeff 0 h x := by
    have spec := Classical.choose_spec (physical I A computes out built ht)
    rw [show pick h=Classical.choose (physical I A computes out built ht) by simp [pick,ht]]
    exact ⟨spec.1,fun x => by simpa only [X,program,ProjectedGates.read,load_id] using spec.2 x⟩
  have yval (y : Fin N → Bool) (h : ℕ) : Y.read y h=E N A.circuit (fun _ => false) y h := by
    simp only [Y,lineProgram,program,ProjectedGates.read,load_lines,E,VV]
  have pinfo {p : Fin N} {h : ℕ} (mem : h∈pg p) : h∈T ∧ p∈points A h :=
    ⟨(mem_filter.mp (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  have linfo {l : Fin N} {h : ℕ} (mem : h∈lg l) : h∈T ∧ l∈lines A h :=
    ⟨(mem_sdiff.mp (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  let outX (l : Fin N) := (lg l).image pick
  let pure (w : ℕ) := dP N A.circuit w=0
  have left := Y.family_count univ (row I) pg pure (pure_closed A)
    (fun p _ q _ diff => four p q diff) (fun p _ h mem => by
      obtain ⟨ht,px⟩ := pinfo mem
      obtain ⟨fr,_,_⟩ := term_info A ht
      obtain ⟨j,hj,instr,_⟩ := fr.2.2
      have before := A.back j hj h instr
      refine ⟨by change h<N+N+A.circuit.gates.length; omega,fr.1,?_⟩
      change Y.read (outside (row I p)) h=false
      rw [yval]
      exact line_silent I A computes out fr px)
  have right := X.family_count univ (col I) outX (fun _ => True) (fun _ _ _ => ⟨trivial,trivial⟩)
    (fun a _ b _ diff => column_four I four a b diff) (fun l _ w hw => by
      obtain ⟨h,mem,rfl⟩ := mem_image.mp hw
      obtain ⟨ht,ly⟩ := linfo mem
      refine ⟨(choice ht).1,trivial,?_⟩
      change X.read (outside (col I l)) (pick h)=false
      rw [(choice ht).2]
      exact point_silent I A computes out (term_info A ht).1 ly)
  have pc : ∑ p : Fin N, (pg p).card ≤ P.card := count_assigned P (points A)
    (fun h hh => (mem_filter.mp hh).2)
  have lc : ∑ l : Fin N, (lg l).card ≤ L.card := count_assigned L (lines A) (fun h hh => by
    obtain ⟨ht,other⟩ := mem_sdiff.mp hh
    exact (small_side I A computes out four (term_info A ht).1).resolve_left
      (fun small => other (mem_filter.mpr ⟨ht,small⟩)))
  have taps : ∑ l : Fin N, (outX l).card ≤ ∑ l : Fin N, (lg l).card :=
    sum_le_sum (fun _ _ => card_image_le)
  have parts : P.card+L.card=T.card := by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have countT : T.card≤A.liveFrontiers.card := card_le_card (filter_subset _ _)
  let pEdges (p : Fin N) := (totalLabels Y.singles (pg p)).image (fun l => (p,l))
  let lEdges (l : Fin N) := (totalLabels X.singles (outX l)).image (fun p => (p,l))
  have covered : edges I ⊆ univ.biUnion pEdges ∪ univ.biUnion lEdges := by
    rintro ⟨p,l⟩ edge
    obtain ⟨h,ht,px,ly⟩ := cover_pair I A computes out (mem_filter.mp edge).2
    by_cases pcen : h∈P
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨p,mem_univ _,mem_image.mpr ⟨l,?_,rfl⟩⟩
      refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨pcen,px⟩,Y.mem_singles.mpr ?_⟩
      exact (yval _ _).trans (mem_filter.mp ly).2
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨l,mem_univ _,mem_image.mpr ⟨p,?_,rfl⟩⟩
      refine mem_biUnion.mpr ⟨pick h,mem_image_of_mem _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,pcen⟩,ly⟩),
        X.mem_singles.mpr ?_⟩
      exact ((choice ht).2 _).trans (mem_filter.mp px).2
  have countP : (univ.biUnion pEdges).card ≤ ∑ p : Fin N, (totalLabels Y.singles (pg p)).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have countL : (univ.biUnion lEdges).card ≤ ∑ l : Fin N, (totalLabels X.singles (outX l)).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have split := (card_le_card covered).trans (card_union_le _ _)
  have xcost : (X.orGates (fun _ => True)).card=cost 0 G := or_count _ _ _ _
  rw [xcost] at right
  rw [←cost_zero] at cap
  have all : (Y.orGates pure).card+pointCost 0 N A.circuit A.circuit.gates.length+
      mixedCost 0 N A.circuit A.circuit.gates.length=cost 0 A.circuit.gates := partition A
  omega

end IncidenceStars
