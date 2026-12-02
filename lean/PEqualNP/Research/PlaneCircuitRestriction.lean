import PEqualNP.Research.HereditaryRestriction
import PEqualNP.Research.PlaneAnchorCounting

/-! # Realizing a capped plane restriction in the binary circuit model -/

namespace PlaneAnchorCounting.Plane
open PEqualNP CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover TopForm
open Finset InnerAndRestriction
open scoped Classical
variable {N d : ℕ} (D : Plane N d)

abbrev Vertex (N : ℕ) := Fin (N+N)
abbrev encode {N : ℕ} : Fin N ⊕ Fin N ≃ Vertex N := finSumFinEquiv
abbrev point (p : Fin N) : Vertex N := encode (.inl p)
abbrev label (l : Fin N) : Vertex N := encode (.inr l)

def pointVertices : Fin N ↪ Vertex N := ⟨point,fun _ _ eq => Sum.inl.inj (encode.injective eq)⟩
def lineVertices : Fin N ↪ Vertex N := ⟨label,fun _ _ eq => Sum.inr.inj (encode.injective eq)⟩

theorem distinct (p l : Fin N) : point p≠label l := by
  intro eq
  have h : (Sum.inl p : Fin N ⊕ Fin N)=Sum.inr l := encode.injective eq
  cases h

def adjacent : Fin N ⊕ Fin N → Fin N ⊕ Fin N → Prop
  | .inl p,.inr l => p∈D.line l
  | .inr l,.inl p => p∈D.line l
  | _,_ => False

def graph : SimpleGraph (Vertex N) where
  Adj u v := D.adjacent (encode.symm u) (encode.symm v)
  symm := ⟨by
    intro u v
    generalize encode.symm u=x, encode.symm v=y
    cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro u; cases encode.symm u <;> exact id⟩

@[simp] theorem point_point (p k : Fin N) : ¬D.graph.Adj (point p) (point k) := by simp only [graph,point,Equiv.symm_apply_apply,adjacent,not_false_eq_true,iff_self]
@[simp] theorem line_line (l k : Fin N) : ¬D.graph.Adj (label l) (label k) := by simp only [graph,label,Equiv.symm_apply_apply,adjacent,not_false_eq_true,iff_self]
@[simp] theorem point_line (p l : Fin N) : D.graph.Adj (point p) (label l) ↔ p∈D.line l := by simp only [graph,point,label,Equiv.symm_apply_apply,adjacent,not_false_eq_true,iff_self]
@[simp] theorem line_point (p l : Fin N) : D.graph.Adj (label l) (point p) ↔ p∈D.line l := by simp only [graph,point,label,Equiv.symm_apply_apply,adjacent,not_false_eq_true,iff_self]

theorem splitVertex (v : Vertex N) : (∃ p, v=point p) ∨ (∃ l, v=label l) := by
  obtain ⟨p,rfl⟩ := encode.surjective v
  cases p with
  | inl p => exact Or.inl ⟨p,rfl⟩
  | inr l => exact Or.inr ⟨l,rfl⟩

theorem four [DecidableRel D.graph.Adj] : NoFourCycle D.graph := by
  intro u v ne
  apply card_le_one.mpr
  intro w hw z hz
  obtain ⟨_,uw,vw⟩ := mem_filter.mp hw
  obtain ⟨_,uz,vz⟩ := mem_filter.mp hz
  rcases splitVertex u with ⟨p,rfl⟩ | ⟨l,rfl⟩ <;> rcases splitVertex v with ⟨k,rfl⟩ | ⟨h,rfl⟩
  · have diff : p≠k := fun eq => ne (eq ▸ rfl)
    obtain ⟨i,_,unq⟩ := D.join p k diff
    rcases splitVertex w with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact (D.point_point _ _ uw).elim
    rcases splitVertex z with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · exact (D.point_point _ _ uz).elim
    exact congrArg label ((unq a ⟨(D.point_line ..).mp uw,(D.point_line ..).mp vw⟩).trans
      (unq b ⟨(D.point_line ..).mp uz,(D.point_line ..).mp vz⟩).symm)
  · rcases splitVertex w with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact (D.point_point _ _ uw).elim
    · exact (D.line_line _ _ vw).elim
  · rcases splitVertex w with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact (D.point_point _ _ vw).elim
    · exact (D.line_line _ _ uw).elim
  · have diff : l≠h := fun eq => ne (eq ▸ rfl)
    obtain ⟨i,_,unq⟩ := D.meet l h diff
    rcases splitVertex w with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · rcases splitVertex z with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · have find (x : Fin N) (u : D.graph.Adj (label l) (point x)) (v : D.graph.Adj (label h) (point x)) : x=i :=
          unq x ⟨(D.incidence ..).mp ((D.line_point ..).mp u),(D.incidence ..).mp ((D.line_point ..).mp v)⟩
        exact congrArg point ((find a uw vw).trans (find b uz vz).symm)
      · exact (D.line_line _ _ uz).elim
    · exact (D.line_line _ _ uw).elim

def points (A : Finset (Vertex N)) := univ.filter (fun p => point p∈A)
def labels (A : Finset (Vertex N)) := univ.filter (fun l => label l∈A)

@[simp] theorem mem_points {A : Finset (Vertex N)} {p : Fin N} : p∈points A ↔ point p∈A := by simp only [points,mem_filter,mem_univ,true_and]
@[simp] theorem mem_labels {A : Finset (Vertex N)} {l : Fin N} : l∈labels A ↔ label l∈A := by simp only [labels,mem_filter,mem_univ,true_and]

theorem split_card (A : Finset (Vertex N)) : (points A).card+(labels A).card=A.card := by
  classical
  have eq : (points A).map pointVertices ∪ (labels A).map lineVertices=A := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨p,hp,rfl⟩ := mem_map.mp h; exact mem_points.mp hp
      · obtain ⟨l,hl,rfl⟩ := mem_map.mp h; exact mem_labels.mp hl
    · intro h
      rcases splitVertex v with ⟨p,rfl⟩ | ⟨l,rfl⟩
      · exact mem_union_left _ (mem_map.mpr ⟨p,mem_points.mpr h,rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨l,mem_labels.mpr h,rfl⟩)
  have dis : Disjoint ((points A).map pointVertices) ((labels A).map lineVertices) := by
    apply disjoint_left.mpr
    intro v p l
    obtain ⟨p,_,a⟩ := mem_map.mp p
    obtain ⟨l,_,b⟩ := mem_map.mp l
    exact distinct p l (a.trans b.symm)
  have cnt := congrArg Finset.card eq
  simpa only [card_union_of_disjoint dis,card_map] using cnt

@[simp] theorem points_insert (A : Finset (Vertex N)) (p : Fin N) : points (insert (point p) A)=insert p (points A) := by
  ext i; simp only [mem_points,mem_insert,show point i=point p ↔ i=p from pointVertices.injective.eq_iff]
@[simp] theorem labels_ins_point (A : Finset (Vertex N)) (p : Fin N) : labels (insert (point p) A)=labels A := by
  ext l; simp only [mem_labels,mem_insert,Ne.symm (distinct p l),false_or]
@[simp] theorem labels_insert (A : Finset (Vertex N)) (l : Fin N) : labels (insert (label l) A)=insert l (labels A) := by
  ext i; simp only [mem_labels,mem_insert,show label i=label l ↔ i=l from lineVertices.injective.eq_iff]
@[simp] theorem points_ins_line (A : Finset (Vertex N)) (l : Fin N) : points (insert (label l) A)=points A := by
  ext p; simp only [mem_points,mem_insert,distinct p l,false_or]

theorem cap_insert {A : Finset (Fin N)} {r : ℕ} {p : Fin N} (old : D.capped A r)
    (unblocked : ∀ l∈D.heavy A r, p∉D.line l) : D.capped (insert p A) r := by
  intro l
  by_cases here : p∈D.line l
  · have room : D.load A l<r := by by_contra! h; exact unblocked l (D.mem_heavy.mpr h) here
    have count := card_insert_le p (A∩D.line l)
    simpa only [load,insert_inter_of_mem here] using count.trans (show (A∩D.line l).card+1≤r from room)
  · simpa only [load,insert_inter_of_notMem here] using old l

def constraint (r : ℕ) (A : Finset (Vertex N)) := Independent D.graph A ∧ D.capped (points A) r ∧ D.dual.capped (labels A) r

def system (r : ℕ) (pos : 0<r) : System D.graph where
  allow := D.constraint r
  empty := by simp [constraint,Independent,capped,load,points,labels]
  single := by
    intro v
    have size := split_card ({v} : Finset (Vertex N))
    rw [card_singleton] at size
    exact ⟨by intro u hu w hw e; exact e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hw).symm),
      fun l => (card_le_card inter_subset_left).trans (by omega : (points {v}).card≤r),
      fun p => (card_le_card inter_subset_left).trans (by omega : (labels {v}).card≤r)⟩
  down := by
    intro A B inc ⟨ind,pc,lc⟩
    exact ⟨fun u hu v hv => ind u (inc hu) v (inc hv),fun l =>
      (D.load_mono (fun w h => mem_points.mpr (inc (mem_points.mp h))) l).trans (pc l),
      fun p => (D.dual.load_mono (fun w h => mem_labels.mpr (inc (mem_labels.mp h))) p).trans (lc p)⟩
  independent := fun _ h => h.1

private theorem ind_insert {A : Finset (Vertex N)} {v : Vertex N} (old : Independent D.graph A)
    (ok : ∀ a∈A, ¬D.graph.Adj v a) : Independent D.graph (insert v A) := by
  intro a ha b hb e
  rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
  · exact e.ne (ea.trans eb.symm)
  · exact ok b hb (ea ▸ e)
  · exact ok a ha (eb ▸ e.symm)
  · exact old a ha b hb e

theorem point_available {A : Finset (Vertex N)} {r : ℕ} (pos : 0<r) (valid : D.constraint r A)
    {p : Fin N} (hp : p∈D.freePoints (points A) (labels A) r) : (D.system r pos).available A (point p) := by
  obtain ⟨_,fresh,notNear,room⟩ := mem_filter.mp hp
  refine ⟨fun h => fresh (mem_points.mpr h),?_⟩
  change Independent D.graph (insert (point p) A) ∧ _
  refine ⟨D.ind_insert valid.1 ?_,?_,?_⟩
  · intro v hv adj
    rcases splitVertex v with ⟨u,rfl⟩ | ⟨l,rfl⟩
    · exact D.point_point _ _ adj
    · exact notNear l (mem_labels.mpr hv) ((D.point_line ..).mp adj)
  · rw [points_insert]; exact D.cap_insert valid.2.1 room
  · rw [labels_ins_point]; exact valid.2.2

theorem line_available {A : Finset (Vertex N)} {r : ℕ} (pos : 0<r) (valid : D.constraint r A)
    {l : Fin N} (hl : l∈D.freeLines (points A) (labels A) r) : (D.system r pos).available A (label l) := by
  obtain ⟨_,fresh,notNear,room⟩ := mem_filter.mp hl
  refine ⟨fun h => fresh (mem_labels.mpr h),?_⟩
  change Independent D.graph (insert (label l) A) ∧ _
  refine ⟨D.ind_insert valid.1 ?_,?_,?_⟩
  · intro v hv adj
    rcases splitVertex v with ⟨p,rfl⟩ | ⟨u,rfl⟩
    · exact notNear p (mem_points.mpr hv) ((D.incidence ..).mp ((D.line_point ..).mp adj))
    · exact D.line_line _ _ adj
  · rw [points_ins_line]; exact valid.2.1
  · rw [labels_insert]; exact D.dual.cap_insert valid.2.2 room

@[simp] theorem remaining_mem (A B : Finset (Fin N)) (r : ℕ) {p l : Fin N} :
    (p,l)∈D.remainingEdges A B r ↔ l∈D.freeLines A B r ∧ p∈D.line l ∧ p∈D.freePoints A B r := by
  simp [remainingEdges,Prod.ext_iff]

theorem dual_remaining (A B : Finset (Fin N)) (r : ℕ) :
    (D.dual.remainingEdges B A r).card≤(D.remainingEdges A B r).card := by
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨l,p⟩ h
    obtain ⟨hp,edge,hl⟩ := (D.dual.remaining_mem ..).mp h
    exact (D.remaining_mem ..).mpr ⟨hl,(D.incidence ..).mpr edge,by simpa [freeLines] using hp⟩
  · exact Prod.swap_injective.injOn

def pairEdge : (Fin N × Fin N) ↪ Sym2 (Vertex N) where
  toFun := fun e => s(point e.1,label e.2)
  inj' := by
    intro e f eq
    rcases Sym2.eq_iff.mp eq with same | mixed
    · exact Prod.ext (pointVertices.injective same.1) (lineVertices.injective same.2)
    · exact (distinct e.1 f.2 mixed.1).elim

theorem circuit_residual [DecidableRel D.graph.Adj] (C : Circuit) (ao : IsAO2 (N+N) C)
    (truth : circuitFun (N+N) C=graphFun D.graph ∅) (r : ℕ) (pos : 0<r) :
    ∃ A B : Finset (Fin N), D.capped A r ∧ D.dual.capped B r ∧
      A.card+B.card≤(innerAnds (N+N) C C.gates.length).card ∧
      (D.remainingEdges A B r).card+(innerAnds (N+N) C C.gates.length).card≤C.size := by
  classical
  obtain ⟨S,valid,small,budget⟩ := (D.system r pos).edge_budget C ao truth D.four
  change D.constraint r S at valid
  refine ⟨points S,labels S,valid.2.1,valid.2.2,(split_card S).le.trans small,?_⟩
  let F := D.system r pos
  have sub : (D.remainingEdges (points S) (labels S) r).map pairEdge ⊆ (F.remainder S).edgeFinset := by
    intro w hw
    obtain ⟨⟨p,l⟩,edge,rfl⟩ := mem_map.mp hw
    obtain ⟨hl,e,hp⟩ := (D.remaining_mem ..).mp edge
    apply SimpleGraph.mem_edgeFinset.mpr
    exact ⟨(D.point_line ..).mpr e,D.point_available pos valid hp,D.line_available pos valid hl⟩
  have le := card_le_card sub
  rw [card_map] at le
  exact (Nat.add_le_add_right le _).trans budget

end PlaneAnchorCounting.Plane
