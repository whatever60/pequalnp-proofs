import PEqualNP.Research.CliqueObstructions

/-!
# A monotone computation for a clique among marked vertices

A color records the loss of one vertex when it covers a nonedge between
marked vertices. A dynamic program on subsets of colors implements this
loss using only positive edge and mark tests. Hashing the small witnesses
from `CliqueObstructions` then gives a single circuit on a whole band.
-/

namespace MarkedClique
open Finset SimpleGraph CliqueObstructions
variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Marked vertices with a color in `I`. Both the marks and the edge bits can vary. -/
def marks (A : Finset V) (h : V → C) (I : Finset C) := A.filter fun u => h u ∈ I

def fiber (A : Finset V) (h : V → C) (c : C) := A.filter fun u => h u = c

omit [DecidableEq V] in
@[simp] theorem in_marks {A : Finset V} {h : V → C} {I : Finset C} {u : V} :
    u ∈ marks A h I ↔ u ∈ A ∧ h u ∈ I := by simp [marks]

omit [DecidableEq V] in
@[simp] theorem in_fiber {A : Finset V} {h : V → C} {c : C} {u : V} :
    u ∈ fiber A h c ↔ u ∈ A ∧ h u = c := by simp [fiber]

theorem split_counts {A : Finset V} {h : V → C} {I : Finset C} {c : C} (hc : c ∈ I) :
    (marks A h I).card = (fiber A h c).card + (marks A h (I.erase c)).card := by
  have eq : marks A h I = fiber A h c ∪ marks A h (I.erase c) := by
    ext u
    by_cases inColor : h u = c <;> simp [inColor, hc]
  rw [eq, card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun u hu h' => (mem_erase.mp (in_marks.mp h').2).1 (in_fiber.mp hu).2)

/-- A chosen set of colors covers every conflict among the given marked vertices.
Two vertices of the same color can conflict, in which case that color is compulsory. -/
def Covers (G : SimpleGraph V) (h : V → C) (S : Finset V) (D : Finset C) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v ∨ h u ∈ D ∨ h v ∈ D

/-- `|marks|` minus the minimum color cover is at least `p`. -/
def score (G : SimpleGraph V) (A : Finset V) (h : V → C) (I : Finset C) (p : ℕ) : Prop :=
  ∃ D ⊆ (marks A h I).image h, Covers G h (marks A h I) D ∧ p + D.card ≤ (marks A h I).card

omit [DecidableEq V] in
theorem score_lower {G : SimpleGraph V} {A : Finset V} {h : V → C} {I : Finset C} {a b : ℕ}
    (ab : a ≤ b) (good : score G A h I b) : score G A h I a := by
  obtain ⟨D, sub, cv, size⟩ := good
  exact ⟨D, sub, cv, by omega⟩

omit [DecidableEq V] in
private theorem restrict_support {A : Finset V} {h : V → C} {I D : Finset C}
    (sub : D ⊆ (marks A h I).image h) (c : C) :
    D.erase c ⊆ (marks A h (I.erase c)).image h := by
  intro d hd
  obtain ⟨x, hx, eq⟩ := mem_image.mp (sub (mem_erase.mp hd).2)
  exact mem_image.mpr ⟨x, in_marks.mpr ⟨(in_marks.mp hx).1,
    mem_erase.mpr ⟨fun bad => (mem_erase.mp hd).1 (eq ▸ bad), (in_marks.mp hx).2⟩⟩, eq⟩

omit [DecidableEq V] in
private theorem restrict_cover {G : SimpleGraph V} {A : Finset V} {h : V → C} {I D : Finset C}
    (cv : Covers G h (marks A h I) D) (c : C) : Covers G h (marks A h (I.erase c)) (D.erase c) := by
  intro u hu v hv uv
  obtain ⟨mu, cu⟩ := in_marks.mp hu
  obtain ⟨mv, cv'⟩ := in_marks.mp hv
  rcases cv u (in_marks.mpr ⟨mu, (mem_erase.mp cu).2⟩) v
      (in_marks.mpr ⟨mv, (mem_erase.mp cv').2⟩) uv with edge | left | right
  · exact Or.inl edge
  · exact Or.inr (Or.inl (mem_erase.mpr ⟨(mem_erase.mp cu).1, left⟩))
  · exact Or.inr (Or.inr (mem_erase.mpr ⟨(mem_erase.mp cv').1, right⟩))

private theorem descend {G : SimpleGraph V} {A : Finset V} {h : V → C} {I D : Finset C} {p : ℕ}
    (sub : D ⊆ (marks A h I).image h) (cv : Covers G h (marks A h I) D)
    (budget : p + D.card ≤ (marks A h I).card) (u : V) (hu : h u ∈ I)
    (choose : u ∉ A ∨ h u ∈ D) :
    score G A h (I.erase (h u)) (p - ((fiber A h (h u)).erase u).card) := by
  have support := restrict_support sub (h u)
  refine ⟨D.erase (h u), support, restrict_cover cv _, ?_⟩
  have bound := (card_le_card support).trans card_image_le
  have allCount := split_counts (A := A) (h := h) hu
  by_cases mark : u ∈ A
  · have inD := choose.resolve_left (not_not_intro mark)
    have one := card_erase_add_one inD
    have other := card_erase_add_one (in_fiber.mpr ⟨mark, rfl⟩ : u ∈ fiber A h (h u))
    omega
  · rw [erase_eq_of_notMem (fun hu => mark (in_fiber.mp hu).1)]
    have size := card_le_card (erase_subset (h u) D)
    omega

private theorem ascend {G : SimpleGraph V} {A : Finset V} {h : V → C} {I : Finset C} {p : ℕ}
    (u : V) (inA : u ∈ A) (hu : h u ∈ I)
    (child : score G A h (I.erase (h u)) (p - ((fiber A h (h u)).erase u).card)) : score G A h I p := by
  obtain ⟨D, ds, covers, budget⟩ := child
  have wasFresh : h u ∉ D := by
    intro member
    obtain ⟨x, hx, eq⟩ := mem_image.mp (ds member)
    exact (mem_erase.mp (in_marks.mp hx).2).1 eq
  refine ⟨insert (h u) D, ?_, ?_, ?_⟩
  · intro d hd
    rcases mem_insert.mp hd with eq | old
    · exact eq ▸ mem_image.mpr ⟨u, in_marks.mpr ⟨inA, hu⟩, rfl⟩
    · obtain ⟨x, hx, eq⟩ := mem_image.mp (ds old)
      exact mem_image.mpr ⟨x, in_marks.mpr ⟨(in_marks.mp hx).1, (mem_erase.mp (in_marks.mp hx).2).2⟩, eq⟩
  · intro x hx y hy xy
    by_cases cx : h x = h u
    · exact Or.inr (Or.inl (mem_insert.mpr (Or.inl cx)))
    by_cases cy : h y = h u
    · exact Or.inr (Or.inr (mem_insert.mpr (Or.inl cy)))
    have x' := in_marks.mpr ⟨(in_marks.mp hx).1, mem_erase.mpr ⟨cx, (in_marks.mp hx).2⟩⟩
    have y' := in_marks.mpr ⟨(in_marks.mp hy).1, mem_erase.mpr ⟨cy, (in_marks.mp hy).2⟩⟩
    rcases covers x x' y y' xy with e | l | r
    · exact Or.inl e
    · exact Or.inr (Or.inl (mem_insert_of_mem l))
    · exact Or.inr (Or.inr (mem_insert_of_mem r))
  · rw [card_insert_of_notMem wasFresh]
    have allCount := split_counts (A := A) (h := h) hu
    have one := card_erase_add_one (in_fiber.mpr ⟨inA, rfl⟩ : u ∈ fiber A h (h u))
    omega

/-- The transition has positive polarity in all edge and mark inputs. Each child uses one
fewer color. The variable threshold is implemented by unary addition (`branch_iff` below). -/
theorem score_step (G : SimpleGraph V) (A : Finset V) (h : V → C) (I : Finset C) (p : ℕ) :
    score G A h I p ↔ p ≤ (marks A h I).card ∧ ∀ u v, h u ∈ I → h v ∈ I → u ≠ v →
      G.Adj u v ∨ score G A h (I.erase (h u)) (p - ((fiber A h (h u)).erase u).card) ∨
      score G A h (I.erase (h v)) (p - ((fiber A h (h v)).erase v).card) := by
  classical
  constructor
  · rintro ⟨D, sub, cv, budget⟩
    refine ⟨by omega, fun u v cu cv' uv => ?_⟩
    by_cases mu : u ∈ A
    · by_cases mv : v ∈ A
      · rcases cv u (in_marks.mpr ⟨mu, cu⟩) v (in_marks.mpr ⟨mv, cv'⟩) uv with e | l | r
        · exact Or.inl e
        · exact Or.inr (Or.inl (descend sub cv budget u cu (Or.inr l)))
        · exact Or.inr (Or.inr (descend sub cv budget v cv' (Or.inr r)))
      · exact Or.inr (Or.inr (descend sub cv budget v cv' (Or.inl mv)))
    · exact Or.inr (Or.inl (descend sub cv budget u cu (Or.inl mu)))
  · rintro ⟨enough, step⟩
    by_cases allEdges : G.IsClique ((marks A h I : Finset V) : Set V)
    · exact ⟨∅, empty_subset _, fun x hx y hy ne => Or.inl (allEdges hx hy ne), by simpa⟩
    have witness : ∃ u ∈ marks A h I, ∃ v ∈ marks A h I, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra no
      push Not at no
      exact allEdges (fun x hx y hy uv => no x hx y hy uv)
    obtain ⟨u, mu, v, mv, uv, no⟩ := witness
    rcases step u v (in_marks.mp mu).2 (in_marks.mp mv).2 uv with edge | l | r
    · exact (no edge).elim
    · exact ascend u (in_marks.mp mu).1 (in_marks.mp mu).2 l
    · exact ascend v (in_marks.mp mv).1 (in_marks.mp mv).2 r

omit [DecidableEq V] in
/-- Unary thresholds use just a bounded disjunction of conjunctions. -/
theorem branch_iff {G : SimpleGraph V} {A : Finset V} {h : V → C} {I : Finset C} (p z : ℕ) :
    score G A h I (p-z) ↔ ∃ b ≤ p, b ≤ z ∧ score G A h I (p-b) := by
  constructor
  · intro yes
    exact ⟨min p z, Nat.min_le_left .., Nat.min_le_right .., by rwa [show p - min p z = p - z by omega]⟩
  · rintro ⟨b, _, bz, yes⟩
    exact score_lower (by omega) yes


/-- `k` marked vertices can lie in a clique. -/
def HasMarkedClique (G : SimpleGraph V) (A : Finset V) (k : ℕ) : Prop :=
  ∃ K ⊆ A, k ≤ K.card ∧ G.IsClique (K : Set V)

/-- Every vertex set of the stated size is assigned distinct colors by at least one map. -/
def Perfect (family : Finset (V → C)) (s : ℕ) : Prop :=
  ∀ W : Finset V, W.card ≤ s → ∃ h ∈ family, Set.InjOn h (W : Set V)

section
variable [Fintype C]

omit [DecidableEq V] in
@[simp] theorem marks_univ (A : Finset V) (h : V → C) : marks A h univ = A := by
  ext v; simp

/-- Every genuine clique passes every coloring, with any number of marks. -/
theorem clique_score {G : SimpleGraph V} {A : Finset V} {k : ℕ} (h : V → C)
    (yes : HasMarkedClique G A k) : score G A h univ k := by
  classical
  obtain ⟨K, sub, size, clique⟩ := yes
  unfold score
  rw [marks_univ]
  refine ⟨(A \ K).image h, image_mono h (sdiff_subset ..), ?_, ?_⟩
  · intro u hu v hv uv
    by_cases ku : u ∈ K
    · by_cases kv : v ∈ K
      · exact Or.inl (clique ku kv uv)
      · exact Or.inr (Or.inr (mem_image_of_mem h (mem_sdiff.mpr ⟨hv, kv⟩)))
    · exact Or.inr (Or.inl (mem_image_of_mem h (mem_sdiff.mpr ⟨hu, ku⟩)))
  · have := card_sdiff_add_card_eq_card sub
    have := card_image_le (s := A \ K) (f := h)
    omega

/-- A coloring injective on an obstruction preserves its full cover requirement. -/
theorem witness_score_bound {G : SimpleGraph V} {A W : Finset V} {a k : ℕ} {h : V → C}
    (sub : W ⊆ A) (bad : Obstructs G a W) (inj : Set.InjOn h (W : Set V))
    (passing : score G A h univ k) : k+a+1 ≤ A.card := by
  classical
  unfold score at passing
  rw [marks_univ] at passing
  obtain ⟨D, _, cover, size⟩ := passing
  let E := W.filter fun u => h u ∈ D
  have es : E ⊆ W := filter_subset ..
  have ec : E.card ≤ D.card := by
    have im : E.image h ⊆ D := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hu).2
    rw [← card_image_of_injOn (f := h) (s := E) (fun _ hx _ hy eq => inj (es hx) (es hy) eq)]
    exact card_le_card im
  have independent : G.IsClique ((W \ E : Finset V) : Set V) := by
    intro u hu v hv uv
    obtain ⟨wu, nu⟩ := mem_sdiff.mp hu
    obtain ⟨wv, nv⟩ := mem_sdiff.mp hv
    rcases cover u (sub wu) v (sub wv) uv with e | l | r
    · exact e
    · exact (nu (mem_filter.mpr ⟨wu, l⟩)).elim
    · exact (nv (mem_filter.mpr ⟨wv, r⟩)).elim
  have := bad (W \ E) (sdiff_subset ..) independent
  have := card_sdiff_add_card_eq_card es
  omega

/-- Correctness on the entire promise `|A| ≤ k+t`. For each hash map the dynamic
program uses `score_step` and stores all thresholds for each subset of colors. -/
theorem perfect_score_iff (G : SimpleGraph V) (A : Finset V) (k t : ℕ)
    (family : Finset (V → C)) (perfect : Perfect family (2*(t+1))) (few : A.card ≤ k+t) :
    (∀ h ∈ family, score G A h univ k) ↔ HasMarkedClique G A k := by
  classical
  refine ⟨fun accepts => ?_, fun yes h _ => clique_score h yes⟩
  obtain ⟨h, hf, _⟩ := perfect ∅ (by simp)
  have count : k ≤ A.card := by
    obtain ⟨D, _, _, size⟩ := accepts h hf
    rw [marks_univ] at size
    omega
  by_contra no
  let a := A.card - k
  have fails : Obstructs G a A := by
    intro K sub clique
    have small : ¬ k ≤ K.card := fun large => no ⟨K, sub, large, clique⟩
    dsimp [a]; omega
  obtain ⟨W, sub, small, bad⟩ := small_obstruction G A fails
  obtain ⟨g, gf, injective⟩ := perfect W (by dsimp [a] at small; omega)
  have impossible := witness_score_bound sub bad injective (accepts g gf)
  dsimp [a] at impossible
  omega

end
end MarkedClique
