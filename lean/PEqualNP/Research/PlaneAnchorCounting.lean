import Mathlib

/-! # Counting collisions among constrained anchors in a projective plane

The ordered pairs of different anchor points are partitioned by their joining
lines. This counts saturated lines and measures how many incidences a union of
pencils counts twice. All statements are symmetric under point-line duality.
-/

namespace PlaneAnchorCounting
open Finset
open scoped Classical

structure Plane (N d : ℕ) where
  line : Fin N → Finset (Fin N)
  pencil : Fin N → Finset (Fin N)
  incidence : ∀ p l, p∈line l ↔ l∈pencil p
  degree : ∀ l, (line l).card=d
  dualDegree : ∀ p, (pencil p).card=d
  join : ∀ p k : Fin N, p≠k → ∃! l, p∈line l ∧ k∈line l
  meet : ∀ l k : Fin N, l≠k → ∃! p, l∈pencil p ∧ k∈pencil p

namespace Plane
variable {N d : ℕ} (D : Plane N d)

def dual : Plane N d := ⟨D.pencil,D.line,fun p l => (D.incidence l p).symm,D.dualDegree,D.degree,D.meet,D.join⟩

@[simp] theorem dual_dual : D.dual.dual=D := by cases D; rfl

def load (A : Finset (Fin N)) (l : Fin N) := (A ∩ D.line l).card

def covered (A : Finset (Fin N)) := univ.filter (fun l => 0<D.load A l)

def heavy (A : Finset (Fin N)) (r : ℕ) := univ.filter (fun l => r≤D.load A l)

def capped (A : Finset (Fin N)) (r : ℕ) := ∀ l, D.load A l≤r

@[simp] theorem mem_covered {A : Finset (Fin N)} {l : Fin N} : l∈D.covered A ↔ ∃ p∈A, p∈D.line l := by
  simp [covered,load,card_pos,Finset.Nonempty]

@[simp] theorem mem_heavy {A : Finset (Fin N)} {r : ℕ} {l : Fin N} : l∈D.heavy A r ↔ r≤D.load A l := by
  simp [heavy]

theorem load_mono {A B : Finset (Fin N)} (sub : A ⊆ B) (l : Fin N) : D.load A l≤D.load B l :=
  card_le_card (inter_subset_inter_right sub)

theorem first_moment (A : Finset (Fin N)) : ∑ l, D.load A l=A.card*d := by
  classical
  have eq (l : Fin N) : D.load A l=∑ p∈A, if p∈D.line l then 1 else 0 := by
    rw [←card_filter]
    apply congrArg Finset.card
    ext p
    simp [load]
  simp_rw [eq]
  rw [sum_comm]
  have col (p : Fin N) : (∑ l : Fin N, if p∈D.line l then 1 else 0)=d := by
    rw [←card_filter]
    apply Eq.trans _ (D.dualDegree p)
    apply congrArg Finset.card
    ext l; simp [D.incidence]
  simp [col]

theorem pair_partition (A : Finset (Fin N)) :
    ∑ l, (D.load A l)*(D.load A l-1)=A.card*(A.card-1) := by
  classical
  let P := fun l => (A∩D.line l).offDiag
  have partition : univ.biUnion P=A.offDiag := by
    ext e
    obtain ⟨p,k⟩ := e
    simp only [mem_biUnion,mem_univ,true_and,P,mem_offDiag,mem_inter]
    constructor
    · rintro ⟨l,⟨pA,_⟩,⟨kA,_⟩,ne⟩; exact ⟨pA,kA,ne⟩
    · rintro ⟨pA,kA,ne⟩
      obtain ⟨l,vals,_⟩ := D.join p k ne
      exact ⟨l,⟨pA,vals.1⟩,⟨kA,vals.2⟩,ne⟩
  have disj : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint P := by
    intro l _ z _ ne
    apply disjoint_left.mpr
    rintro ⟨p,k⟩ pl pk
    obtain ⟨hl,kl,diff⟩ := mem_offDiag.mp pl
    obtain ⟨hz,kz,_⟩ := mem_offDiag.mp pk
    obtain ⟨w,_,uni⟩ := D.join p k diff
    exact ne ((uni l ⟨(mem_inter.mp hl).2,(mem_inter.mp kl).2⟩).trans
      (uni z ⟨(mem_inter.mp hz).2,(mem_inter.mp kz).2⟩).symm)
  have equal := congrArg Finset.card partition
  rw [card_biUnion disj] at equal
  simpa only [P,load,offDiag_card,Nat.mul_sub_one] using equal

theorem total_excess (A : Finset (Fin N)) :
    (D.covered A).card+(∑ l, (D.load A l-1))=A.card*d := by
  rw [←D.first_moment A,covered,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  split <;> omega

theorem incidence_loss (A : Finset (Fin N)) {r : ℕ} (cap : D.capped A r) :
    A.card*(A.card-1) ≤ r*(A.card*d-(D.covered A).card) := by
  have excess := D.total_excess A
  have diff : A.card*d-(D.covered A).card=∑ l, (D.load A l-1) := by omega
  rw [diff,mul_sum,←D.pair_partition A]
  exact sum_le_sum fun l _ => Nat.mul_le_mul_right _ (cap l)

theorem heavy_count (A : Finset (Fin N)) (r : ℕ) :
    (D.heavy A r).card*(r*(r-1)) ≤ A.card*(A.card-1) := by
  rw [←D.pair_partition A]
  calc
    _ = ∑ _l∈D.heavy A r, r*(r-1) := by simp
    _ ≤ ∑ l∈D.heavy A r, (D.load A l)*(D.load A l-1) := by
      apply sum_le_sum
      intro l hl
      have h := D.mem_heavy.mp hl
      exact Nat.mul_le_mul h (by omega)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem meet_count {l k : Fin N} (ne : l≠k) : (D.line l∩D.line k).card≤1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨p,_,unq⟩ := D.meet l k ne
  have hk (x : Fin N) (hx : x∈D.line l∩D.line k) : x=p :=
    unq x ⟨(D.incidence ..).mp (mem_inter.mp hx).1,(D.incidence ..).mp (mem_inter.mp hx).2⟩
  exact (hk a ha).trans (hk b hb).symm

/-- Available point terminals after selecting A points and B lines and limiting
the number of point anchors on a line to r. -/
def freePoints (A B : Finset (Fin N)) (r : ℕ) := univ.filter (fun p =>
  p∉A ∧ (∀ l∈B, p∉D.line l) ∧ ∀ l∈D.heavy A r, p∉D.line l)

abbrev freeLines (A B : Finset (Fin N)) (r : ℕ) := D.dual.freePoints B A r

theorem free_line_count (A B : Finset (Fin N)) (r : ℕ) :
    N≤(D.freeLines A B r).card+B.card+(D.covered A).card+d*(D.dual.heavy B r).card := by
  classical
  let T := (D.dual.heavy B r).biUnion D.pencil
  have sub : univ ⊆ ((D.freeLines A B r∪B)∪D.covered A)∪T := by
    intro l _
    by_cases anchor : l∈B
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ anchor))
    by_cases neighbor : l∈D.covered A
    · exact mem_union_left _ (mem_union_right _ neighbor)
    by_cases extra : l∈T
    · exact mem_union_right _ extra
    apply mem_union_left _ (mem_union_left _ (mem_union_left _ _))
    refine mem_filter.mpr ⟨mem_univ _,anchor,?_,?_⟩
    · intro p hp hl
      exact neighbor (D.mem_covered.mpr ⟨p,hp,(D.incidence ..).mpr hl⟩)
    · intro p hp hl
      exact extra (mem_biUnion.mpr ⟨p,hp,hl⟩)
  have size : T.card≤d*(D.dual.heavy B r).card := calc
    _ ≤ ∑ p∈D.dual.heavy B r, (D.pencil p).card := card_biUnion_le
    _ = _ := by simp [D.dualDegree,Nat.mul_comm]
  have all := (card_le_card sub).trans (card_union_le _ _)
  have two := card_union_le (D.freeLines A B r∪B) (D.covered A)
  have one := card_union_le (D.freeLines A B r) B
  rw [card_univ,Fintype.card_fin] at all
  omega

/-- A surviving line meets each chosen line, and each saturated line of point
anchors, in at most one point. -/
theorem free_degree (A B : Finset (Fin N)) (r : ℕ) (pos : 0<r) {l : Fin N} (hl : l∈D.freeLines A B r) :
    d≤(D.line l∩D.freePoints A B r).card+B.card+(D.heavy A r).card := by
  classical
  obtain ⟨_,fresh,neighbors,_⟩ := mem_filter.mp hl
  have old (p : Fin N) (on : p∈D.line l) : p∉A := fun a => neighbors p a ((D.incidence ..).mp on)
  have empty : D.load A l=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    (fun p h => old p (mem_inter.mp h).2 (mem_inter.mp h).1))
  have notHeavy : l∉D.heavy A r := fun h => (by have := D.mem_heavy.mp h; omega)
  let S := B∪D.heavy A r
  have cheap : (S.biUnion (fun k => D.line l∩D.line k)).card≤S.card := calc
    _ ≤ ∑ k∈S, (D.line l∩D.line k).card := card_biUnion_le
    _ ≤ ∑ _k∈S, 1 := sum_le_sum fun k hk => D.meet_count (fun eq =>
      (mem_union.mp (eq ▸ hk)).elim fresh notHeavy)
    _ = _ := by simp
  have cover : D.line l ⊆ (D.line l∩D.freePoints A B r)∪S.biUnion (fun k => D.line l∩D.line k) := by
    intro p on
    by_cases keep : ∀ k∈S, p∉D.line k
    · exact mem_union_left _ (mem_inter.mpr ⟨on,mem_filter.mpr ⟨mem_univ _,old p on,
        fun k h => keep k (mem_union_left _ h),fun k h => keep k (mem_union_right _ h)⟩⟩)
    · push_neg at keep
      obtain ⟨k,mem,hit⟩ := keep
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem,mem_inter.mpr ⟨on,hit⟩⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have costs : S.card≤B.card+(D.heavy A r).card := card_union_le _ _
  rw [D.degree] at bound
  omega

noncomputable def remainingEdges (A B : Finset (Fin N)) (r : ℕ) :=
  (D.freeLines A B r).biUnion (fun l => (D.line l∩D.freePoints A B r).image (fun p => (p,l)))

theorem remaining_card (A B : Finset (Fin N)) (r : ℕ) :
    (D.remainingEdges A B r).card=∑ l∈D.freeLines A B r, (D.line l∩D.freePoints A B r).card := by
  unfold remainingEdges
  rw [card_biUnion]
  · apply sum_congr rfl
    intro l _; exact card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro e ha hb
    obtain ⟨_,_,x⟩ := mem_image.mp ha
    obtain ⟨_,_,y⟩ := mem_image.mp hb
    exact ne (congrArg Prod.snd (x.trans y.symm))

theorem remaining_lower (A B : Finset (Fin N)) (r : ℕ) (pos : 0<r) :
    (D.freeLines A B r).card*(d-B.card-(D.heavy A r).card)≤(D.remainingEdges A B r).card := by
  rw [D.remaining_card]
  calc
    _ = ∑ _l∈D.freeLines A B r, (d-B.card-(D.heavy A r).card) := by simp
    _ ≤ _ := sum_le_sum fun l h => by have := D.free_degree A B r pos h; omega

end Plane
end PlaneAnchorCounting
