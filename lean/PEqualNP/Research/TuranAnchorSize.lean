module

public import PEqualNP.Research.TuranAnchor

/-! # Edge counts in the balanced anchor construction

Relative to equal conflict cliques, the anchor deletes exactly one edge,
disabling a state adds one edge, and incompatibilities between different
parts contribute all the remaining edges.
-/

public section
namespace TuranAnchorSize
open Finset SimpleGraph TuranAnchor
open scoped Classical
variable {I Q : Type*} [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q]

def tag : Vertex I Q → Option I
  | .inl (i,_) => some i
  | .inr _ => none
def val : Vertex I Q → Q
  | .inl (_,v) => v
  | .inr v => v
def pack : Option I → Q → Vertex I Q
  | some i,v => .inl (i,v)
  | none,v => .inr v

@[simp] theorem tag_pack (i : Option I) (v : Q) : tag (pack i v)=i := by cases i <;> rfl
@[simp] theorem val_pack (i : Option I) (v : Q) : val (pack i v)=v := by cases i <;> rfl
@[simp] theorem pack_tag (u : Vertex I Q) : pack (tag u) (val u)=u := by rcases u with ⟨i,v⟩|v <;> rfl

def base : SimpleGraph (Vertex I Q) where
  Adj u v := u≠v ∧ tag u=tag v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem base_degree (u : Vertex I Q) : base.degree u=Fintype.card Q-1 := by
  classical
  let S := (univ : Finset Q).erase (val u)
  have nbr : base.neighborFinset u=S.image (pack (tag u)) := by
    ext v
    rw [mem_neighborFinset]
    constructor
    · rintro ⟨ne,eq⟩
      refine mem_image.mpr ⟨val v,mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
      · intro same
        exact ne (by calc
          u = pack (tag u) (val u) := (pack_tag u).symm
          _ = pack (tag v) (val v) := by rw [eq,same]
          _ = v := pack_tag v)
      · rw [eq,pack_tag]
    · intro mem
      obtain ⟨w,ws,rfl⟩ := mem_image.mp mem
      refine ⟨fun h => (mem_erase.mp ws).1 ?_,(tag_pack _ _).symm⟩
      simpa using congrArg val h.symm
  rw [←card_neighborFinset_eq_degree,nbr,card_image_of_injective]
  · simp [S]
  · intro x y eq
    simpa using congrArg val eq

theorem base_size : 2*(base (I := I) (Q := Q)).edgeFinset.card=
    (Fintype.card I+1)*Fintype.card Q*(Fintype.card Q-1) := by
  rw [←SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [base_degree,sum_const,card_univ,nsmul_eq_mul]
  change Fintype.card ((I × Q) ⊕ Q)*(Fintype.card Q-1)=_
  rw [Fintype.card_sum,Fintype.card_prod]
  ring

variable (a b : Q) (ne : a≠b) (allowed : I × Q → Prop) (edge : I × Q → I × Q → Prop)
variable (sym : ∀ x y, edge x y → edge y x)

def anchorEdge : Sym2 (Vertex I Q) := s(Sum.inr a,Sum.inr b)
def port (x : I × Q) : Sym2 (Vertex I Q) := s(Sum.inl x,Sum.inr a)
noncomputable def disabled : Finset (I × Q) := univ.filter (fun x => ¬allowed x)
def crossPair (x y : I × Q) : Sym2 (Vertex I Q) := s(Sum.inl x,Sum.inl y)
noncomputable def crossings : Finset (Sym2 (Vertex I Q)) :=
  (univ.filter (fun xy : (I × Q) × (I × Q) => xy.1.1≠xy.2.1 ∧ ¬edge xy.1 xy.2)).image
    (fun xy => crossPair xy.1 xy.2)

theorem cross_iff (e : Sym2 (Vertex I Q)) : e∈crossings edge ↔
    ∃ x y : I × Q, x.1≠y.1 ∧ ¬edge x y ∧ crossPair x y=e := by
  constructor
  · rintro mem
    obtain ⟨⟨x,y⟩,m,eq⟩ := mem_image.mp mem
    exact ⟨x,y,(mem_filter.mp m).2.1,(mem_filter.mp m).2.2,eq⟩
  · rintro ⟨x,y,dif,no,eq⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,dif,no⟩,eq⟩

include ne in
theorem anchor_in_base : anchorEdge (I := I) a b∈base.edgeFinset :=
  mem_edgeFinset.mpr (show base.Adj (Sum.inr a : Vertex I Q) (Sum.inr b) from
    ⟨fun e => ne (Sum.inr.inj e),rfl⟩)

theorem port_injective : Function.Injective (port (I := I) a) := by
  intro x y eq
  rcases Sym2.eq_iff.mp eq with h|h
  · exact Sum.inl.inj h.1
  · cases h.1

include sym in
theorem normal_cross (x y : I × Q) : crossPair x y∈crossings edge ↔
    x.1≠y.1 ∧ ¬edge x y := by
  constructor
  · intro h
    obtain ⟨u,v,ne',no,eq⟩ := (cross_iff edge _).mp h
    rcases Sym2.eq_iff.mp eq with pair|pair
    · have ux : u=x := Sum.inl.inj pair.1
      have vy : v=y := Sum.inl.inj pair.2
      subst u; subst v; exact ⟨ne',no⟩
    · have uy : u=y := Sum.inl.inj pair.1
      have vx : v=x := Sum.inl.inj pair.2
      subst u; subst v; exact ⟨ne'.symm,fun xy => no (sym _ _ xy)⟩
  · exact fun h => (cross_iff edge _).mpr ⟨x,y,h.1,h.2,rfl⟩

theorem decomposition :
    (graph a b ne allowed edge sym)ᶜ.edgeFinset=
    (base.edgeFinset.erase (anchorEdge a b) ∪ (disabled allowed).image (port a)) ∪ crossings edge := by
  classical
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rcases u with x|z <;> rcases v with y|w
    · have ec : s(Sum.inl x,Sum.inl y)∈crossings edge ↔ x.1≠y.1 ∧ ¬edge x y :=
        normal_cross edge sym x y
      simp only [mem_union,mem_erase,mem_edgeFinset,mem_edgeSet,compl_adj,ec]
      rcases x with ⟨i,u⟩; rcases y with ⟨j,v⟩
      by_cases ij : i=j <;> by_cases uv : u=v <;>
        simp [graph,links,base,tag,anchorEdge,port,Sym2.eq_iff,disabled,ij,uv]
    · simp only [mem_union,mem_erase,mem_edgeFinset,mem_edgeSet,compl_adj,cross_iff]
      rcases x with ⟨i,u⟩
      simp [graph,links,base,tag,anchorEdge,port,crossPair,Sym2.eq_iff,disabled,eq_comm,and_comm]
    · simp only [mem_union,mem_erase,mem_edgeFinset,mem_edgeSet,compl_adj,cross_iff]
      rcases y with ⟨j,v⟩
      simp [graph,links,base,tag,anchorEdge,port,crossPair,Sym2.eq_iff,disabled,eq_comm,and_comm]
    · simp only [mem_edgeFinset,mem_edgeSet,compl_adj,mem_union,mem_erase,cross_iff]
      simp [graph,links,base,tag,anchorEdge,port,crossPair,Sym2.eq_iff,disabled]
      tauto

theorem edge_account :
    (graph a b ne allowed edge sym)ᶜ.edgeFinset.card+1=
      (base (I := I) (Q := Q)).edgeFinset.card+(disabled allowed).card+(crossings edge).card := by
  classical
  have portOutside : Disjoint base.edgeFinset ((disabled allowed).image (port a)) := by
    apply Finset.disjoint_left.mpr
    intro e hbase hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    have no : base.Adj (Sum.inl x) (Sum.inr a) := mem_edgeFinset.mp hbase
    cases no.2
  have crossOutside : Disjoint (base.edgeFinset.erase (anchorEdge a b)∪(disabled allowed).image (port a)) (crossings edge) := by
    apply Finset.disjoint_left.mpr
    intro e mem cross
    obtain ⟨x,y,dif,_,rfl⟩ := (cross_iff edge e).mp cross
    rcases mem_union.mp mem with hb|hp
    · have atBase : base.Adj (Sum.inl x) (Sum.inl y) := mem_edgeFinset.mp (mem_erase.mp hb).2
      exact dif (Option.some.inj atBase.2)
    · obtain ⟨z,_,eq⟩ := mem_image.mp hp
      rcases Sym2.eq_iff.mp eq with h|h <;> cases h.2
  rw [decomposition,card_union_of_disjoint crossOutside,
    card_union_of_disjoint (portOutside.mono_left (erase_subset ..)),
    card_image_of_injective _ (port_injective a)]
  have count := card_erase_add_one (anchor_in_base (I := I) a b ne)
  omega

end TuranAnchorSize
