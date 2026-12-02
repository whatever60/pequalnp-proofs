import PEqualNP.Research.ProjectedGates
import PEqualNP.Research.FrontierTransposition

/-!
# Frontier rectangles for a C4-free incidence function

On singleton point and line inputs each frontier term gives a rectangle. No four-cycle
forces it into a star. Its unrestricted behavior on the opposite side is a partial
Boolean sum with the entire corresponding neighborhood as a reference set.
-/

namespace IncidenceStars
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_1943 PEqualNP.Outside.L_meta_1943.Base
open PartialNeighborhoods ProjectedGates WeightedCircuit Finset
open scoped Classical

variable {N : ℕ} (I : Fin N → Fin N → Prop)

noncomputable def row (p : Fin N) := univ.filter (I p)
noncomputable def col (l : Fin N) := univ.filter (fun p => I p l)
noncomputable def edges := (univ : Finset (Fin N × Fin N)).filter fun e => I e.1 e.2

@[simp] theorem mem_row {p l : Fin N} : l ∈ row I p ↔ I p l := by simp [row]
@[simp] theorem mem_col {p l : Fin N} : p ∈ col I l ↔ I p l := by simp [col]

def FourFree := ∀ p q : Fin N, p≠q → (row I p ∩ row I q).card≤1

theorem column_four (four : FourFree I) (a b : Fin N) (ne : a≠b) : (col I a ∩ col I b).card≤1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra diff
  obtain ⟨pa,pb⟩ := mem_inter.mp hp
  obtain ⟨qa,qb⟩ := mem_inter.mp hq
  exact ne (card_le_one.mp (four p q diff) a (by simp_all) b (by simp_all))

variable (A : Paths.Network N)

def Computes := ∀ x y, E N A.circuit x y A.circuit.output=true ↔ ∃ p l, I p l ∧ x p=true ∧ y l=true

noncomputable def points (h : ℕ) := univ.filter (fun p => A.coeff 0 h (one p)=true)
noncomputable def lines (h : ℕ) := univ.filter (fun l => E N A.circuit (fun _ => false) (one l) h=true)
noncomputable def terms := A.liveFrontiers.filter (fun h => (points A h).Nonempty ∧ (lines A h).Nonempty)

theorem term_info {h : ℕ} (mem : h∈terms A) : Fr N A.circuit h ∧ (points A h).Nonempty ∧ (lines A h).Nonempty := by
  obtain ⟨hf,pos,live⟩ := mem_filter.mp mem
  exact ⟨(mem_filter.mp hf).2.1,pos,live⟩

theorem term_sound (computes : Computes I A) (out : A.mixed A.circuit.output) {h : ℕ}
    (fr : Fr N A.circuit h) (x y : Fin N → Bool)
    (cx : A.coeff 0 h x=true) (cy : E N A.circuit (fun _ => false) y h=true) :
    ∃ p l, I p l ∧ x p=true ∧ y l=true :=
  (computes x y).mp ((A.decomposition out x y).mpr (Or.inr ⟨h,fr,cy,cx⟩))

theorem rectangle (computes : Computes I A) (out : A.mixed A.circuit.output)
    {h : ℕ} (fr : Fr N A.circuit h) {p l : Fin N} (px : p∈points A h) (ly : l∈lines A h) : I p l := by
  obtain ⟨u,v,edge,hp,hl⟩ := term_sound I A computes out fr (one p) (one l)
    (mem_filter.mp px).2 (mem_filter.mp ly).2
  simpa [one] using (show ∃ u v, I u v ∧ one p u=true ∧ one l v=true from ⟨u,v,edge,hp,hl⟩)

theorem small_side (computes : Computes I A) (out : A.mixed A.circuit.output) (four : FourFree I)
    {h : ℕ} (fr : Fr N A.circuit h) : (points A h).card≤1 ∨ (lines A h).card≤1 := by
  by_cases small : (points A h).card≤1
  · exact Or.inl small
  · obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp (by omega : 1<(points A h).card)
    exact Or.inr ((card_le_card (show lines A h ⊆ row I p ∩ row I q from fun l hl =>
      mem_inter.mpr ⟨(mem_row I).mpr (rectangle I A computes out fr hp hl),
        (mem_row I).mpr (rectangle I A computes out fr hq hl)⟩)).trans (four p q diff))

theorem cover_pair (computes : Computes I A) (out : A.mixed A.circuit.output)
    {p l : Fin N} (edge : I p l) : ∃ h∈terms A, p∈points A h ∧ l∈lines A h := by
  have on := (computes (one p) (one l)).mpr ⟨p,l,edge,by simp [one],by simp [one]⟩
  rcases (A.decomposition out _ _).mp on with base | ⟨h,fr,y,x⟩
  · obtain ⟨_,_,_,_,bad⟩ := (computes _ _).mp base
    contradiction
  · have px : p∈points A h := mem_filter.mpr ⟨mem_univ _,x⟩
    have ly : l∈lines A h := mem_filter.mpr ⟨mem_univ _,y⟩
    obtain ⟨j,hj,mem,_⟩ := fr.2.2
    have bound := A.back j hj h mem
    have live : h∈A.liveFrontiers := mem_filter.mpr ⟨mem_range.mpr (by omega),fr,one p,x⟩
    exact ⟨h,mem_filter.mpr ⟨live,⟨p,px⟩,l,ly⟩,px,ly⟩

theorem line_silent (computes : Computes I A) (out : A.mixed A.circuit.output)
    {h : ℕ} (fr : Fr N A.circuit h) {p : Fin N} (px : p∈points A h) :
    E N A.circuit (fun _ => false) (outside (row I p)) h=false := by
  by_contra no
  have y := Bool.eq_true_of_not_eq_false no
  obtain ⟨u,l,edge,hit,off⟩ := term_sound I A computes out fr _ _ (mem_filter.mp px).2 y
  have eq : u=p := by simpa [one] using hit
  exact (show l ∉ row I p by simpa [outside] using off) ((mem_row I).mpr (eq ▸ edge))

theorem point_silent (computes : Computes I A) (out : A.mixed A.circuit.output)
    {h : ℕ} (fr : Fr N A.circuit h) {l : Fin N} (ly : l∈lines A h) :
    A.coeff 0 h (outside (col I l))=false := by
  by_contra no
  have x := Bool.eq_true_of_not_eq_false no
  obtain ⟨p,v,edge,off,hit⟩ := term_sound I A computes out fr _ _ x (mem_filter.mp ly).2
  have eq : v=l := by simpa [one] using hit
  exact (show p ∉ col I l by simpa [outside] using off) ((mem_col I).mpr (eq ▸ edge))

/-- A live rectangle coefficient is a physical wire. An always-true coefficient would
accept a line singleton with no point inputs. -/
theorem physical (computes : Computes I A) (out : A.mixed A.circuit.output) {G : List Gate}
    (built : A.Built G 0) {h : ℕ} (mem : h∈terms A) : Has N G (A.coeff 0 h) := by
  obtain ⟨fr,⟨p,px⟩,⟨l,ly⟩⟩ := term_info A mem
  rcases built h with zero | const | wire
  · have on := (mem_filter.mp px).2
    change A.coeff 0 h (one p)=true at on
    rw [zero] at on
    contradiction
  · have off := point_silent I A computes out fr ly
    rw [const] at off
    contradiction
  · exact wire

noncomputable abbrev lineProgram := program A.circuit A.binary A.back (lineVars N)

theorem degree_coverage (w : ℕ) (bound : w<N+N+A.circuit.gates.length) :
    0<dP N A.circuit w ∨ 0<dL N A.circuit w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  by_cases inp : w<N+N
  · by_cases point : w<N
    · exact Or.inl (by rw [dP_in N A.circuit w inp,ifp point]; decide)
    · exact Or.inr (by rw [dL_in N A.circuit w inp,ifp (by omega)]; decide)
  let j := w-(N+N)
  have eq : w=N+N+j := by dsimp only [j]; omega
  have valid : j<A.circuit.gates.length := by omega
  obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary j valid
  · have lt := A.back j valid a (by simp [mul])
    rcases ih a (by omega) (by omega) with p | l
    · have val : dP N A.circuit w=dP N A.circuit a+dP N A.circuit b := eq ▸ D_and _ _ _ A.back j valid a b mul
      exact Or.inl (by omega)
    · have val : dL N A.circuit w=dL N A.circuit a+dL N A.circuit b := eq ▸ D_and _ _ _ A.back j valid a b mul
      exact Or.inr (by omega)
  · have lt := A.back j valid a (by simp [add])
    rcases ih a (by omega) (by omega) with p | l
    · have val : dP N A.circuit w=max (dP N A.circuit a) (dP N A.circuit b) := eq ▸ D_or _ _ _ A.back j valid a b add
      exact Or.inl (val ▸ p.trans_le (le_max_left _ _))
    · have val : dL N A.circuit w=max (dL N A.circuit a) (dL N A.circuit b) := eq ▸ D_or _ _ _ A.back j valid a b add
      exact Or.inr (val ▸ l.trans_le (le_max_left _ _))

theorem pure_closed (j : ℕ) (valid : j<A.circuit.gates.length) (pure : dP N A.circuit (N+N+j)=0) :
    dP N A.circuit ((lineProgram A).left j)=0 ∧ dP N A.circuit ((lineProgram A).right j)=0 := by
  obtain ⟨a,b,mul | add⟩ := gate_shape A.circuit A.binary j valid
  · have eq := D_and _ (range N) _ A.back j valid a b mul
    change dP N A.circuit (N+N+j)=dP N A.circuit a+dP N A.circuit b at eq
    simpa [lineProgram,program,mul] using (show dP N A.circuit a=0 ∧ dP N A.circuit b=0 by omega)
  · have eq := D_or _ (range N) _ A.back j valid a b add
    change dP N A.circuit (N+N+j)=max (dP N A.circuit a) (dP N A.circuit b) at eq
    have la := le_max_left (dP N A.circuit a) (dP N A.circuit b)
    have lb := le_max_right (dP N A.circuit a) (dP N A.circuit b)
    simpa [lineProgram,program,add] using (show dP N A.circuit a=0 ∧ dP N A.circuit b=0 by omega)

theorem partition :
    (((lineProgram A).orGates (fun w => dP N A.circuit w=0)).card +
      pointCost 0 N A.circuit A.circuit.gates.length) + mixedCost 0 N A.circuit A.circuit.gates.length =
        cost 0 A.circuit.gates := by
  rw [←price_sum 0 A.circuit]
  unfold Program.orGates
  rw [card_filter]
  unfold pointCost mixedCost
  simp only [lineProgram,program]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have valid : j<A.circuit.gates.length := mem_range.mp hj
  have cover := degree_coverage A (N+N+j) (by omega)
  by_cases yes : (gateAt A.circuit j).op=GateOp.or
  · simp only [price,yes,decide_true,true_and,ite_true]
    split_ifs <;> omega
  · simp [price,yes]

end IncidenceStars
