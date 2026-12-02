import Mathlib

/-! Retractions for the graph sequence in Ying Xie's Proposition 8.3,
  Nullstellensatz degree under Hajós joins and vertex identifications,
  arXiv 2609.14865v1. The paper supplies the initial degree seven.
  The companion note and independent finite-base checker are in notes. -/

namespace PEqualNP.Research.HajosPlateau

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- For an undirected edge, a third vertex seeing exactly one endpoint witnesses
that the edge belongs to an induced three-vertex path. -/
def Dist (G : SimpleGraph V) (u v z : V) : Prop :=
  z ≠ u ∧ z ≠ v ∧ ((G.Adj u z ∧ ¬ G.Adj v z) ∨ (G.Adj v z ∧ ¬ G.Adj u z))

theorem dist_swap {u v z : V} (h : Dist G u v z) : Dist G v u z := by
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

def stable (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ z, Dist G u v z
  symm := ⟨fun _ _ ⟨h,z,hz⟩ => ⟨h.symm,z,dist_swap hz⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Twins (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ ∀ z, z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)

def Pair {X : Type} (a b u v : X) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

theorem pair_swap {X : Type} {a b u v : X} (h : Pair a b u v) : Pair a b v u := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Pair]

theorem safe {a b u v : V} (ht : Twins G a b) (h : (stable G).Adj u v) : ¬ Pair a b u v := by
  obtain ⟨_,z,hn⟩ := h
  intro h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have he := ht.2 z hn.1 hn.2.1
    rcases hn.2.2 with ⟨hs,hf⟩ | ⟨hs,hf⟩
    · exact hf (he.1 hs)
    · exact hf (he.2 hs)
  · have he := ht.2 z hn.2.1 hn.1
    rcases hn.2.2 with ⟨hs,hf⟩ | ⟨hs,hf⟩
    · exact hf (he.2 hs)
    · exact hf (he.1 hs)

/-- Old vertices induce the old graph with just the selected twin edge erased. -/
structure Step (G : SimpleGraph V) (H : SimpleGraph W) where
  a : V
  b : V
  twins : Twins G a b
  old : V → W
  injective : Function.Injective old
  induced : ∀ u v, H.Adj (old u) (old v) ↔ G.Adj u v ∧ ¬ Pair a b u v
  fold : H →g G
  fixed : ∀ v, fold (old v) = v

theorem Step.protect (s : Step G H) {u v : V} (h : (stable G).Adj u v) :
    (stable H).Adj (s.old u) (s.old v) := by
  have liftEdge {x y : V} (hp : (stable G).Adj x y) : H.Adj (s.old x) (s.old y) :=
    (s.induced x y).2 ⟨hp.1, safe s.twins hp⟩
  have liftPath {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : ¬G.Adj y z)
      (hzy : z ≠ y) : H.Adj (s.old x) (s.old z) ∧ ¬H.Adj (s.old y) (s.old z) := by
    refine ⟨liftEdge ⟨hxz,y,hxy.ne.symm,hzy.symm,Or.inl ⟨hxy, fun e => hyz e.symm⟩⟩,
      fun e => hyz ((s.induced y z).1 e).1⟩
  obtain ⟨z,hd⟩ := h.2
  refine ⟨liftEdge h, s.old z, fun he => hd.1 (s.injective he),
    fun he => hd.2.1 (s.injective he), ?_⟩
  rcases hd.2.2 with ⟨he,hn⟩ | ⟨he,hn⟩
  · exact Or.inl (liftPath h.1 he hn hd.2.1)
  · exact Or.inr (liftPath h.1.symm he hn hd.1)

abbrev Ports (U : Set V) := V ⊕ {v // v ∈ U}

def original {U : Set V} : Ports U → V := Sum.elim id Subtype.val
def isLeft {U : Set V} : Ports U → Prop := Sum.elim (fun _ => True) (fun _ => False)
def isRight {U : Set V} : Ports U → Prop := Sum.elim (fun v => v ∉ U) (fun _ => True)

def CutAdj (G : SimpleGraph V) (a b : V) (U : Set V) (hb : b ∈ U) (x y : Ports U) : Prop :=
  (((isLeft x ∧ isLeft y) ∨ (isRight x ∧ isRight y)) ∧
    G.Adj (original x) (original y) ∧ ¬ Pair a b (original x) (original y)) ∨
  Pair (Sum.inl b) (Sum.inr ⟨b,hb⟩) x y

def compressed (G : SimpleGraph V) (a b : V) (U : Set V) (hb : b ∈ U) : SimpleGraph (Ports U) where
  Adj := CutAdj G a b U hb
  symm := by
    constructor
    intro x y h
    rcases h with ⟨side,e,hn⟩ | br
    · exact Or.inl ⟨side.imp And.symm And.symm, e.symm, fun ht => hn (pair_swap ht)⟩
    · exact Or.inr (pair_swap br)
  loopless := ⟨by
    intro x h
    rcases h with ⟨_,e,_⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact e.ne rfl
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2⟩

def foldFn {U : Set V} [DecidableEq V] (a b : V) : Ports U → V :=
  Sum.elim id (fun v => if v.val = b then a else v.val)

theorem fold_right {a b : V} {x y : V} [DecidableEq V] (ht : Twins G a b)
    (e : G.Adj x y) (hn : ¬Pair a b x y) :
    G.Adj (if x = b then a else x) (if y = b then a else y) := by
  split_ifs with hx hy hy
  · subst_vars; exact (e.ne rfl).elim
  · subst x
    have hya : y ≠ a := fun h => hn (Or.inr ⟨rfl,h⟩)
    exact (ht.2 y hya hy).2 e
  · subst y
    have hxa : x ≠ a := fun h => hn (Or.inl ⟨h,rfl⟩)
    exact ((ht.2 x hxa hx).2 e.symm).symm
  · exact e

noncomputable def compressStep {a b : V} (ht : Twins G a b) (U : Set V) (hb : b ∈ U) :
    Step G (compressed G a b U hb) := by
  classical
  refine ⟨a,b,ht,Sum.inl,Sum.inl_injective,?_,⟨foldFn a b,?_⟩,fun _ => rfl⟩
  · intro x y
    change CutAdj _ _ _ _ _ _ _ ↔ _
    simp [CutAdj,isLeft,isRight,original,Pair]
  · intro x y h
    change CutAdj _ _ _ _ _ _ _ at h
    rcases h with ⟨side,e,hn⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases side with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · cases x <;> cases y <;> simp_all [isLeft,foldFn,original]
      · have same (v : Ports U) (hr : isRight v) :
            foldFn a b v = if original v = b then a else original v := by
          cases v with
          | inl v =>
            have ne : v ≠ b := fun h => hr (h ▸ hb)
            simp [original,foldFn,ne]
          | inr v => rfl
        simpa only [same x h1,same y h2] using fold_right ht e hn
    · simpa [foldFn] using ht.1.symm
    · simpa [foldFn] using ht.1

end PEqualNP.Research.HajosPlateau

namespace PEqualNP.Research.HajosPlateau

open MvPolynomial
variable {V W F : Type} [Field F]

noncomputable def edgePoly (F : Type) [Field F] (k : ℕ) (u v : V) : MvPolynomial V F :=
  ∑ j ∈ Finset.range k, X u ^ (k - 1 - j) * X v ^ j

/-- An ordinary Bayer generator times a multiplier of total degree at most d. -/
def generator (F : Type) [Field F] (k d : ℕ) (G : SimpleGraph V) :
    Set (MvPolynomial V F) := {p | ∃ r : MvPolynomial V F, r.totalDegree ≤ d ∧
        ((∃ u, p = r * (X u ^ k - 1)) ∨
         (∃ u v, G.Adj u v ∧ p = r * edgePoly F k u v))}

/-- A certificate is a finite linear combination of allowed multiples equal to one. -/
def Bayer (F : Type) [Field F] (k d : ℕ) (G : SimpleGraph V) : Prop :=
  (1 : MvPolynomial V F) ∈ Submodule.span F (generator F k d G)

theorem cert_map (k d : ℕ) {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (h : Bayer F k d G) : Bayer F k d H := by
  let alg := MvPolynomial.rename (R := F) (f : V → W)
  have into : Submodule.span F (generator F k d G) ≤
      (Submodule.span F (generator F k d H)).comap alg.toLinearMap := by
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨r,hr,hp⟩ := hp
    change alg p ∈ Submodule.span F (generator F k d H)
    apply Submodule.subset_span
    refine ⟨alg r, MvPolynomial.totalDegree_rename_le _ _ |>.trans hr, ?_⟩
    rcases hp with ⟨u,rfl⟩ | ⟨u,v,hu,rfl⟩
    · exact Or.inl ⟨f u, by simp [alg]⟩
    · exact Or.inr ⟨f u,f v,f.map_rel' hu,by simp [alg,edgePoly]⟩
  have hx := into h
  change alg 1 ∈ Submodule.span F (generator F k d H) at hx
  simpa [Bayer] using hx

end PEqualNP.Research.HajosPlateau

namespace PEqualNP.Research.HajosPlateau

def getNat (xs : Array ℕ) (i : ℕ) : ℕ := (xs[i]?).getD 0

def bit (xs : Array ℕ) (u v : ℕ) : Bool := (getNat xs u).testBit v

def matrixGraph (n : ℕ) (xs : Array ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ bit xs u v = true ∧ bit xs v u = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance matrixDec (n : ℕ) (xs : Array ℕ) : DecidableRel (matrixGraph n xs).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ bit xs u v = true ∧ bit xs v u = true))

-- Bit j of row i is the adjacency of i and j. The finite tables are checked
-- against the labelled diamond-chain seed and the compression rule below.
def rows : ℕ → Array ℕ
  | 0 => #[112, 480, 1920, 7680, 6145, 286787, 35, 49158, 524294, 1036, 524, 4120, 2072, 393248, 786592, 3670144, 15728640, 12591104, 24608, 49408, 2195456, 1146880, 8585216, 4390912]
  | 1 => #[112, 480, 1920, 234888704, 201332737, 286787, 35, 16826374, 17301510, 16777228, 33554444, 4120, 2072, 393248, 786592, 3670144, 15728640, 12591104, 24608, 49408, 2195456, 1146880, 8585216, 4390912, 33555328, 16778248, 134217752, 67108888]
  | 2 => #[112, 480, 1920, 234888704, 738203649, 286787, 35, 16826374, 17301510, 285212684, 301989900, 268435480, 536870936, 393248, 786592, 3224895616, 3236954112, 12591104, 24608, 49408, 2195456, 1146880, 8585216, 4390912, 33555328, 285213704, 402653208, 335544344, 771755520, 268439568, 2147581952, 1073840128]
  | 3 => #[112, 480, 1920, 234888704, 738203649, 286787, 35, 4311793670, 17301510, 285212684, 301989900, 268435480, 536870936, 393248, 786592, 3224895616, 63366496256, 51552198656, 24608, 4295016704, 4295065600, 8590032896, 8585216, 4390912, 33555328, 285213704, 402653208, 335544344, 771755520, 268439568, 6442549248, 5368807424, 11812733056, 4297129984, 34359934976, 17180065792]
  | 4 => #[112, 480, 1920, 824868609536, 825371924481, 286787, 35, 4311793670, 17301510, 285212684, 301989900, 268435480, 536870936, 393248, 786592, 3224895616, 63366496256, 188991152128, 24608, 4295016704, 73014542336, 77309509632, 68719673344, 137439150080, 33555328, 285213704, 402653208, 335544344, 825405476352, 268439568, 75162025984, 74088284160, 11812733056, 73016606720, 103079411712, 85899542528, 200797061120, 68727996416, 550024249368, 275146342424]
  | 5 => #[112, 480, 1920, 824868609536, 3024395180033, 286787, 35, 4311793670, 17301510, 1099796840460, 1099813617676, 1099780063256, 1100048498712, 393248, 786592, 13197364428928, 13257506029568, 188991152128, 24608, 4295016704, 73014542336, 77309509632, 68719673344, 137439150080, 33555328, 1099796841480, 1099780063256, 2199291691032, 3024428731904, 268439568, 75162025984, 74088284160, 13205952266368, 73016606720, 103079411712, 85899542528, 13394936594432, 68727996416, 1649535877144, 1374657970200, 3023757647360, 1099914280976, 8869107564544, 4471061053440]
  | 6 => #[112, 480, 1920, 824868609536, 3024395180033, 286787, 35, 17596497838086, 17301510, 1099796840460, 1099813617676, 1099780063256, 1100048498712, 393248, 786592, 13197364428928, 259548110651392, 211295223685120, 24608, 17596481061120, 17665200586752, 17669495554048, 68719673344, 137439150080, 33555328, 1099796841480, 1099780063256, 2199291691032, 3024428731904, 268439568, 17665200586752, 35257386631168, 48390324355200, 73016606720, 103079411712, 85899542528, 259685541216256, 68727996416, 1649535877144, 1374657970200, 3023757647360, 1099914280976, 26461293608960, 22063247097856, 48379589034112, 17667348037632, 140806208028672, 70437463851008]
  | 7 => #[112, 480, 1920, 3378524589137408, 3380724115707905, 286787, 35, 17596497838086, 17301510, 1099796840460, 1099813617676, 1099780063256, 1100048498712, 393248, 786592, 13197364428928, 259548110651392, 774245177106432, 24608, 17596481061120, 299140177297408, 299144472264704, 281543696384000, 281612415860736, 33555328, 1099796841480, 1099780063256, 2199291691032, 3380724149259776, 268439568, 299140177297408, 316732363341824, 48390324355200, 281547993317376, 281543696384000, 563018673094656, 822635494637568, 68727996416, 1649535877144, 1374657970200, 3380723478175232, 1099914280976, 307936270319616, 303538223808512, 48379589034112, 299142324748288, 422281184739328, 351912440561664, 822463704334336, 281578056056832, 2252899593748504, 1126999686905880]
  | _ => #[]

-- The first 26 labels of round one span the common retract.
def anchorRows : Array ℕ := #[112, 480, 1920, 33562112, 6145, 286787, 35, 16826374, 17301510, 16777228, 33554444, 4120, 2072, 393248, 786592, 3670144, 15728640, 12591104, 24608, 49408, 2195456, 1146880, 8585216, 4390912, 33555328, 16778248]

-- At round seven the section fixes 17 labels and moves nine. At earlier
-- rounds its entries are the images under the successive backward folds.
def sectionTable : ℕ → Array ℕ
  | 0 => #[]
  | 1 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 26, 27, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  | 2 => #[0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 26, 27, 13, 14, 15, 16, 17, 18, 19, 30, 31, 22, 23, 24, 25]
  | 3 => #[0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 26, 27, 13, 14, 32, 16, 17, 18, 19, 30, 31, 34, 35, 24, 25]
  | 4 => #[0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 26, 27, 13, 14, 32, 36, 17, 18, 19, 30, 31, 34, 35, 24, 25]
  | 5 => #[0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 41, 27, 13, 14, 32, 36, 17, 18, 19, 30, 31, 34, 35, 24, 25]
  | 6 => #[0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 41, 27, 13, 14, 32, 36, 17, 18, 19, 45, 31, 34, 35, 24, 25]
  | 7 => #[0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 41, 27, 13, 14, 32, 36, 17, 18, 19, 45, 31, 49, 35, 24, 25]
  | _ => #[]

def retractionTable : ℕ → Array ℕ
  | 0 => #[]
  | 1 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12]
  | 2 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 3, 11, 20, 21]
  | 3 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23]
  | 4 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23, 16, 22, 11, 12]
  | 5 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23, 16, 22, 11, 12, 3, 11, 20, 21]
  | 6 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23, 16, 22, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23]
  | 7 => #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23, 16, 22, 11, 12, 3, 11, 20, 21, 15, 20, 22, 23, 16, 22, 11, 12]
  | _ => #[]


def order (t : ℕ) := 24 + 4*t
abbrev stage (t : ℕ) := matrixGraph (order t) (rows t)
abbrev anchor := matrixGraph 26 anchorRows

def spine (t : ℕ) (i : Fin 26) : Fin (order t) :=
  ⟨getNat (sectionTable t) i % order t, Nat.mod_lt _ (by simp [order])⟩

def retract (t : ℕ) (i : Fin (order t)) : Fin 26 :=
  ⟨getNat (retractionTable t) i % 26, Nat.mod_lt _ (by decide)⟩

-- The selected edge, spare edge and external neighbor in the first seven rounds.
def choices : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (9,10,11,12,2)
  | 1 => (11,12,20,21,3)
  | 2 => (20,21,22,23,15)
  | 3 => (22,23,26,27,16)
  | 4 => (26,27,30,31,3)
  | 5 => (30,31,34,35,15)
  | 6 => (34,35,38,39,16)
  | _ => (0,0,0,0,0)

def rangePairs (n : ℕ) := (List.range n).flatMap fun a =>
  ((List.range n).filter (fun b => a < b)).map (fun b => (a,b))

def eligible (A : Array ℕ) (p : ℕ × ℕ) : Bool :=
  let (u,v) := p
  bit A u v && (getNat A u ||| 2^u == getNat A v ||| 2^v) &&
    decide (3 ≤ ((List.range A.size).filter (fun z => bit A u z)).length)

def choiceOK (t : ℕ) : Bool :=
  let (a,b,u,v,w) := choices t
  let A := rows t
  let cand := (rangePairs A.size).filter (eligible A)
  (w < b && b < u && u < v) && cand.head? == some (a,b) &&
    cand.find? (fun (x,y) => x != a && x != b && y != a && y != b) == some (u,v) &&
    (List.range A.size).find? (fun z => z != b && bit A a z) == some w

def roundEntry (t x y : ℕ) : Bool :=
  let A := rows t
  let n := A.size
  let (a,b,u,v,w) := choices t
  let U := [w,b,u,v]
  let src := fun z => if z < n then z else U[z-n]?.getD 0
  let right := fun z => decide (n ≤ z) || !U.contains z
  let copyB := n + 1
  let i := src x
  let j := src y
  let retained := bit A i j && !((i == a && j == b) || (i == b && j == a))
  (((x < n && y < n) || (right x && right y)) && retained) ||
    (x == b && y == copyB) || (x == copyB && y == b)

def roundOK (t : ℕ) : Bool :=
  let A := rows (t+1)
  A.size == order (t+1) && (List.range A.size).all fun x =>
    (List.range A.size).all fun y => bit A x y == roundEntry t x y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem actual_prefix : ∀ t : Fin 7, choiceOK t = true ∧ roundOK t = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem prefix_maps : ∀ j : Fin 7, let t := j.val+1
    (∀ x y, anchor.Adj x y → (stage t).Adj (spine t x) (spine t y)) ∧
    (∀ x y, (stage t).Adj x y → anchor.Adj (retract t x) (retract t y)) ∧
    (∀ x, retract t (spine t x) = x) := by
  decide +kernel

instance stableMatrixDec (n : ℕ) (A : Array ℕ) : DecidableRel (stable (matrixGraph n A)).Adj :=
  fun u v => inferInstanceAs (Decidable ((matrixGraph n A).Adj u v ∧
    ∃ z : Fin n, z ≠ u ∧ z ≠ v ∧
      (((matrixGraph n A).Adj u z ∧ ¬(matrixGraph n A).Adj v z) ∨
       ((matrixGraph n A).Adj v z ∧ ¬(matrixGraph n A).Adj u z))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem permanent_edges : ∀ u v, anchor.Adj u v → (stable (stage 7)).Adj (spine 7 u) (spine 7 v) := by
  decide +kernel

-- Reconstruct Xie's quotient seed from the two ordered closed diamond chains.
def canonical (u v : ℕ) : ℕ × ℕ := (min u v,max u v)
def chainEdges : List (ℕ × ℕ) :=
  (0,4) :: (List.range 4).flatMap fun i =>
    let p := 5+2*i
    let q := p+1
    [(i,p),(i,q),(i+1,p),(i+1,q),(p,q)]

def seedEdges : List (ℕ × ℕ) :=
  let right := fun x => if x = 7 then 7 else if x < 7 then 13+x else 12+x
  let quotient := fun x => if x = 18 then 5 else if x > 18 then x-1 else x
  let retained := chainEdges.erase (7,8)
  let both := (8,right 8) :: (retained ++ retained.map (fun (u,v) => (right u, right v)))
  both.map fun (u,v) => canonical (quotient u) (quotient v)

set_option maxRecDepth 100000 in
theorem actual_seed : ∀ u v : Fin 24, bit (rows 0) u v =
    seedEdges.contains (canonical u v) := by decide +kernel

def foldFirst (i : Fin (order 1)) : Fin (order 0) :=
  ⟨(if i.val < 24 then i.val else getNat #[2,9,11,12] (i.val-24)) % 24,
    Nat.mod_lt _ (by decide)⟩

theorem first_to_seed : ∀ i j, (stage 1).Adj i j → (stage 0).Adj (foldFirst i) (foldFirst j) :=
  by decide +kernel

end PEqualNP.Research.HajosPlateau

namespace PEqualNP.Research.HajosPlateau

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

structure Retracts (B : SimpleGraph V) (G : SimpleGraph W) where
  sectionMap : B →g G
  returnMap : G →g B
  leftInverse : Function.LeftInverse returnMap sectionMap

structure Persistent (B : SimpleGraph V) (G : SimpleGraph W) where
  sectionMap : B →g stable G
  returnMap : G →g B
  leftInverse : Function.LeftInverse returnMap sectionMap

def Persistent.retract {B : SimpleGraph V} {J : SimpleGraph W} (p : Persistent B J) : Retracts B J :=
  ⟨⟨p.sectionMap,fun e => (p.sectionMap.map_rel' e).1⟩,p.returnMap,p.leftInverse⟩

def Persistent.advance {X : Type} {B : SimpleGraph X} (p : Persistent B G) (s : Step G H) :
    Persistent B H where
  sectionMap := ⟨s.old ∘ p.sectionMap,fun he => s.protect (p.sectionMap.map_rel' he)⟩
  returnMap := ⟨p.returnMap ∘ s.fold,fun he => p.returnMap.map_rel' (s.fold.map_rel' he)⟩
  leftInverse := fun i => by
    change p.returnMap (s.fold (s.old (p.sectionMap i))) = i
    rw [s.fixed, p.leftInverse]

def firstSeven (j : Fin 7) : Retracts anchor (stage (j.val+1)) := by
  obtain ⟨hs,hr,hi⟩ := prefix_maps j
  exact ⟨⟨spine _,fun {x y} => hs x y⟩,⟨retract _,fun {x y} => hr x y⟩,hi⟩

def seventh : Persistent anchor (stage 7) :=
  ⟨⟨spine 7, fun {x y} => permanent_edges x y⟩,
    (firstSeven 6).returnMap, (firstSeven 6).leftInverse⟩

/-- The family permits any subsequent compression of an adjacent true-twin pair,
with arbitrary duplicated set containing the second endpoint but not the first. -/
inductive AfterSeven : (V : Type) → SimpleGraph V → Prop
  | start : AfterSeven (Fin (order 7)) (stage 7)
  | move {V : Type} {G : SimpleGraph V} (earlier : AfterSeven V G) {a b : V}
      (eligible : Twins G a b) (U : Set V) (ha : a ∉ U) (hb : b ∈ U) :
      AfterSeven (Ports U) (compressed G a b U hb)

inductive Member : (V : Type) → SimpleGraph V → Prop
  | initial (j : Fin 7) : Member (Fin (order (j.val+1))) (stage (j.val+1))
  | tail {V : Type} {G : SimpleGraph V} (h : AfterSeven V G) : Member V G

theorem after_persistent (h : AfterSeven V G) : Nonempty (Persistent anchor G) := by
  induction h with
  | start => exact ⟨seventh⟩
  | move _ ht U _ hb ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.advance (compressStep ht U hb)⟩

theorem common_retract (h : Member V G) : Nonempty (Retracts anchor G) := by
  cases h with
  | initial j => exact ⟨firstSeven j⟩
  | tail hg => exact (after_persistent hg).map Persistent.retract

theorem retract_degree {B : SimpleGraph V} {J : SimpleGraph W}
    (r : Retracts B J) (F : Type) [Field F] (k d : ℕ) :
    Bayer F k d J ↔ Bayer F k d B :=
  ⟨cert_map k d r.returnMap,cert_map k d r.sectionMap⟩

theorem all_degrees (F : Type) [Field F] (k d : ℕ) (h : Member V G) :
    Bayer F k d G ↔ Bayer F k d (stage 1) := by
  obtain ⟨r⟩ := common_retract h
  exact (retract_degree r F k d).trans (retract_degree (firstSeven 0) F k d).symm

/-- Applying the equality to the finite base degree gives exact degree seven. -/
theorem degree_seven (base : Bayer (ZMod 2) 3 7 (stage 1) ∧
    ∀ d, d < 7 → ¬Bayer (ZMod 2) 3 d (stage 1)) (h : Member V G) :
    Bayer (ZMod 2) 3 7 G ∧ ∀ d, d < 7 → ¬Bayer (ZMod 2) 3 d G :=
  ⟨(all_degrees _ _ _ h).2 base.1,fun d hd hc => base.2 d hd ((all_degrees _ _ _ h).1 hc)⟩

end PEqualNP.Research.HajosPlateau

namespace PEqualNP.Research.HajosPlateau

variable {V W X : Type} {B : SimpleGraph X} {G : SimpleGraph V} {H : SimpleGraph W}

def Persistent.iso (p : Persistent B G) (e : G ≃g H) : Persistent B H := by
  refine ⟨⟨fun i => e (p.sectionMap i), ?_⟩,
    ⟨fun j => p.returnMap (e.symm j),fun hh => p.returnMap.map_rel' (e.symm.map_rel_iff'.2 hh)⟩,
    fun i => ?_⟩
  · intro x y he
    obtain ⟨ed,z,hn⟩ := p.sectionMap.map_rel' he
    refine ⟨e.map_rel_iff'.2 ed,e z,fun h => hn.1 (e.injective h),
      fun h => hn.2.1 (e.injective h), ?_⟩
    rcases hn.2.2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact Or.inl ⟨e.map_rel_iff'.2 hx,fun h => hy (e.map_rel_iff'.1 h)⟩
    · exact Or.inr ⟨e.map_rel_iff'.2 hy,fun h => hx (e.map_rel_iff'.1 h)⟩
  · change p.returnMap (e.symm (e (p.sectionMap i))) = i
    simpa using p.leftInverse i

theorem sequence {V : ℕ → Type} {J : (n : ℕ) → SimpleGraph (V n)}
    (e : stage 7 ≃g J 0) (steps : ∀ n, Nonempty (Step (J n) (J (n+1)))) (n : ℕ) :
    Nonempty (Persistent anchor (J n)) := by
  induction n with
  | zero => exact ⟨seventh.iso e⟩
  | succ n ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨s⟩ := steps n
    exact ⟨p.advance s⟩

end PEqualNP.Research.HajosPlateau

open PEqualNP.Research.HajosPlateau

theorem PEqualNP.Research.HajosPlateau :
  let board := fun (n : ℕ) (rows : Array ℕ) =>
    let bit := fun (u v : Fin n) => ((rows[u.val]?).getD 0).testBit v.val = true
    (⟨fun u v => u ≠ v ∧ bit u v ∧ bit v u,
      ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩,
      ⟨fun _ h => h.1 rfl⟩⟩ : SimpleGraph (Fin n))
  let B := board 26 #[112, 480, 1920, 33562112, 6145, 286787, 35, 16826374, 17301510, 16777228, 33554444, 4120, 2072, 393248, 786592, 3670144, 15728640, 12591104, 24608, 49408, 2195456, 1146880, 8585216, 4390912, 33555328, 16778248]
  let first := board 28 #[112, 480, 1920, 234888704, 201332737, 286787, 35, 16826374, 17301510, 16777228, 33554444, 4120, 2072, 393248, 786592, 3670144, 15728640, 12591104, 24608, 49408, 2195456, 1146880, 8585216, 4390912, 33555328, 16778248, 134217752, 67108888]
  let seventhGraph := board 52 #[112, 480, 1920, 3378524589137408, 3380724115707905, 286787, 35, 17596497838086, 17301510, 1099796840460, 1099813617676, 1099780063256, 1100048498712, 393248, 786592, 13197364428928, 259548110651392, 774245177106432, 24608, 17596481061120, 299140177297408, 299144472264704, 281543696384000, 281612415860736, 33555328, 1099796841480, 1099780063256, 2199291691032, 3380724149259776, 268439568, 299140177297408, 316732363341824, 48390324355200, 281547993317376, 281543696384000, 563018673094656, 822635494637568, 68727996416, 1649535877144, 1374657970200, 3380723478175232, 1099914280976, 307936270319616, 303538223808512, 48379589034112, 299142324748288, 422281184739328, 351912440561664, 822463704334336, 281578056056832, 2252899593748504, 1126999686905880]
  let cert := fun {X : Type} (G : SimpleGraph X) (d : ℕ) =>
    (1 : MvPolynomial X (ZMod 2)) ∈ Submodule.span (ZMod 2)
      {p | ∃ r : MvPolynomial X (ZMod 2), r.totalDegree ≤ d ∧
        ((∃ u, p = r * (MvPolynomial.X u ^ 3 - 1)) ∨
         (∃ u v, G.Adj u v ∧ p = r * ∑ j ∈ Finset.range 3,
           MvPolynomial.X u ^ (3-1-j) * MvPolynomial.X v ^ j))}
  ∀ (V : ℕ → Type) (J : (t : ℕ) → SimpleGraph (V t)),
    (seventhGraph ≃g J 0) →
    (∀ t, ∃ a b : V t, (J t).Adj a b ∧
      (∀ z, z ≠ a → z ≠ b → ((J t).Adj a z ↔ (J t).Adj b z)) ∧
      ∃ old : V t → V (t+1), Function.Injective old ∧
        (∀ u v, (J (t+1)).Adj (old u) (old v) ↔ (J t).Adj u v ∧
          ¬((u=a ∧ v=b) ∨ (u=b ∧ v=a))) ∧
        ∃ fold : J (t+1) →g J t, ∀ u, fold (old u) = u) →
    ∀ t, (∃ (s : B →g J t) (r : J t →g B), Function.LeftInverse r s) ∧
      ∀ d, cert (J t) d ↔ cert first d := by
  intro board B first seventhGraph cert V J iso next t
  change stage 7 ≃g J 0 at iso
  have steps (n : ℕ) : Nonempty (Step (J n) (J (n+1))) := by
    obtain ⟨a,b,hab,ht,i,hi,he,f,hf⟩ := next n
    exact ⟨a,b,⟨hab,ht⟩,i,hi,he,f,hf⟩
  obtain ⟨p⟩ := sequence iso steps t
  have h := p.retract
  exact ⟨⟨h.sectionMap,h.returnMap,h.leftInverse⟩,
    fun d => (retract_degree h (ZMod 2) 3 d).trans
      (retract_degree (firstSeven 0) (ZMod 2) 3 d).symm⟩
