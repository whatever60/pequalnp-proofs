import PEqualNP.Outside.L_pcx_570
import PEqualNP.Outside.L_pcx_571

/-!
# Exact shared-column requirements for a single perfect-matching test

For a connected bipartite relation containing an induced matching of size three,
testing all activations and testing just the inputs with at most two active marks
have the same realizable interface parameters. Both are characterized by the
biclique cover number. The cycle on twice m vertices gives a sharp family.
-/

namespace MatchingCuts

variable {p q : ℕ}

/-- The union of the indicated rectangles is exactly the edge relation. -/
def Covers (G : Finset (Fin p × Fin q)) {r : ℕ}
    (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)) : Prop :=
  ∀ i j, (i,j) ∈ G ↔ ∃ h, i ∈ U h ∧ j ∈ V h

def CoverAtMost (G : Finset (Fin p × Fin q)) (b : ℕ) : Prop :=
  ∃ r ≤ b, ∃ (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)), Covers G U V

def InducedTriple (G : Finset (Fin p × Fin q)) : Prop :=
  ∃ (u : Fin 3 → Fin p) (v : Fin 3 → Fin q), ∀ i j, (u i,v j) ∈ G ↔ i = j

/-- Every two incident left vertices are joined by a path of common-neighbor
steps. Isolated vertices have no effect on a rectangle cover. -/
def EdgeConnected (G : Finset (Fin p × Fin q)) : Prop :=
  ∀ i j i' j', (i,j) ∈ G → (i',j') ∈ G →
    Relation.ReflTransGen (fun a b => ∃ c, (a,c) ∈ G ∧ (b,c) ∈ G) i i'

/-- The shared columns have cardinality s. Exactly k of them must be matched
into the left panel. A left or right input activates one specified board cell. -/
def Realizes (G : Finset (Fin p × Fin q)) (s k : ℕ)
    (domain : Finset (Fin p) → Finset (Fin q) → Prop) : Prop :=
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  ∃ (n : ℕ) (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n),
    let S := Finset.univ \ (C ∪ J)
    let L := A.product (C ∪ S)
    let R := (Finset.univ \ A).product (J ∪ S)
    Disjoint C J ∧ S.card = s ∧ A.card = C.card + k ∧ Function.Injective P ∧
    Function.Injective Q ∧ Finset.univ.image P ⊆ L ∧ Finset.univ.image Q ⊆ R ∧
    F ⊆ L ∪ R ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
    ∀ X Y, domain X Y →
      ((∃ a : Equiv.Perm (Fin n), ∀ i, (i,a i) ∈ F ∪ (X.image P ∪ Y.image Q)) ↔
        ∃ i ∈ X, ∃ j ∈ Y, (i,j) ∈ G)

abbrev TwoMarks (X : Finset (Fin p)) (Y : Finset (Fin q)) : Prop := X.card + Y.card ≤ 2
abbrev AllMarks (_ : Finset (Fin p)) (_ : Finset (Fin q)) : Prop := True

private theorem from_finset {m : ℕ} (G : Finset (Fin p × Fin q)) (T : Finset (Fin m))
    (U : Fin m → Finset (Fin p)) (V : Fin m → Finset (Fin q))
    (h : ∀ i j, (i,j) ∈ G ↔ ∃ t ∈ T, i ∈ U t ∧ j ∈ V t) :
    ∃ (U' : Fin T.card → Finset (Fin p)) (V' : Fin T.card → Finset (Fin q)), Covers G U' V' := by
  classical
  let e := T.equivFin
  refine ⟨fun t => U (e.symm t).val, fun t => V (e.symm t).val, ?_⟩
  intro i j
  rw [h]
  constructor
  · rintro ⟨t,ht,hi,hj⟩
    exact ⟨e ⟨t,ht⟩, by simpa using hi, by simpa using hj⟩
  · rintro ⟨t,hi,hj⟩
    exact ⟨_, (e.symm t).property, hi, hj⟩

/-- Connectivity forces the rectangles covering actual edges to have a single
orientation. The proof only uses the local two-mark behavior of the given board. -/
theorem necessary (G : Finset (Fin p × Fin q)) (s k : ℕ) (hc : EdgeConnected G)
    (ht : InducedTriple G) (hr : Realizes G s k TwoMarks) :
    CoverAtMost G (max k (s-k) + 1) := by
  classical
  obtain ⟨n,A,C,J,F,P,Q,hCJ,hs,hk,hP,hQ,hPl,hQr,hF,hdis,hquery⟩ := hr
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨H,K,U,V,x,y,_,_,cH,cK,cover,color⟩ :=
    PEqualNP.Outside.L_pcx_570 p q n G A C J F P Q hCJ hP hQ hPl hQr hF hdis ht hquery
  obtain ⟨u,v,h3⟩ := ht
  have hbase := (h3 0 0).2 rfl
  have hxy : ∀ i j, (i,j) ∈ G → x i = y j := by
    intro i j hij
    obtain ⟨h,hh,hi,hj⟩ := (cover i j).1 hij
    obtain ⟨hx,hy⟩ := color h hh i hi j hj
    exact hx.trans hy.symm
  have hmono : ∀ i j, (i,j) ∈ G → x i = x (u 0) := by
    intro i j hij
    have hpath := hc _ _ _ _ hbase hij
    clear hij
    induction hpath with
    | refl => rfl
    | tail path step ih =>
      obtain ⟨c,ha,hb⟩ := step
      exact (hxy _ _ hb).trans ((hxy _ _ ha).symm.trans ih)
  have hside : ∀ i j h, h ∈ H ∪ K → i ∈ U h → j ∈ V h → @decide (h ∈ H) (Classical.propDecidable _) = x (u 0) := by
    intro i j h hh hi hj
    have h₁ := (color h hh i hi j hj).1
    have h₂ := hmono i j ((cover i j).2 ⟨h,hh,hi,hj⟩)
    exact h₁.symm.trans h₂
  have cH' : H.card ≤ s-k+1 := by simpa [hs, hk] using cH
  have cK' : K.card ≤ k+1 := by simpa [hk] using cK
  cases hex : x (u 0) with
  | false =>
    refine ⟨K.card, cK'.trans (Nat.add_le_add_right (le_max_left _ _) _),
      from_finset G K U V (fun i j => ?_)⟩
    constructor
    · intro hij
      obtain ⟨h,hh,hi,hj⟩ := (cover i j).1 hij
      have hh' := (hside i j h hh hi hj).trans hex
      have hn : h ∉ H := by simpa using hh'
      exact ⟨h, (Finset.mem_union.mp hh).resolve_left hn, hi, hj⟩
    · rintro ⟨h,hh,hi,hj⟩
      exact (cover i j).2 ⟨h,Finset.mem_union_right _ hh,hi,hj⟩
  | true =>
    refine ⟨H.card, cH'.trans (Nat.add_le_add_right (le_max_right _ _) _),
      from_finset G H U V (fun i j => ?_)⟩
    constructor
    · intro hij
      obtain ⟨h,hh,hi,hj⟩ := (cover i j).1 hij
      have hh' := (hside i j h hh hi hj).trans hex
      exact ⟨h, by simpa using hh', hi,hj⟩
    · rintro ⟨h,hh,hi,hj⟩
      exact (cover i j).2 ⟨h,Finset.mem_union_left _ hh,hi,hj⟩

/-- One rectangle cover constructs a board exact on every activation. -/
theorem sufficient (G : Finset (Fin p × Fin q)) (s k : ℕ) (hk : 0 < k) (hks : k < s)
    (hc : CoverAtMost G (max k (s-k) + 1)) : Realizes G s k AllMarks := by
  classical
  letI : DecidableEq (Fin p) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (Fin q) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨r,hr,U,V,hcov⟩ := hc
  obtain ⟨A,C,J,F,P,Q,hCJ,hS,hA,hP,hQ,hPl,hQr,hF,hdis,_,_,counts⟩ :=
    PEqualNP.Outside.L_pcx_571 p q s k r hk hks hr U V
  refine ⟨_,A,C,J,F,P,Q,hCJ,hS,hA,hP,hQ,hPl,hQr,hF,hdis,?_⟩
  intro X Y _
  specialize counts X Y
  have mul_pos_nat (a b : ℕ) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
    simp only [Nat.pos_iff_ne_zero, ne_eq, mul_eq_zero, not_or]
  have hpos := congrArg (fun z : ℕ => 0 < z) counts
  simp only [Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ, true_and,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mul_pos_nat] at hpos
  rw [eq_iff_iff] at hpos
  constructor
  · intro ha
    obtain ⟨h,hX,hY⟩ := hpos.1 ha
    obtain ⟨i,hi⟩ := hX
    obtain ⟨j,hj⟩ := hY
    obtain ⟨hXi,hUi⟩ := Finset.mem_inter.mp hi
    obtain ⟨hYj,hVj⟩ := Finset.mem_inter.mp hj
    exact ⟨i,hXi,j,hYj,(hcov i j).2 ⟨h,hUi,hVj⟩⟩
  · rintro ⟨i,hXi,j,hYj,hij⟩
    obtain ⟨h,hUi,hVj⟩ := (hcov i j).1 hij
    exact hpos.2 ⟨h,⟨i,Finset.mem_inter.mpr ⟨hXi,hUi⟩⟩,⟨j,Finset.mem_inter.mpr ⟨hYj,hVj⟩⟩⟩

theorem restrict_domain (G : Finset (Fin p × Fin q)) (s k : ℕ)
    (hr : Realizes G s k AllMarks) : Realizes G s k TwoMarks := by
  obtain ⟨n,A,C,J,F,P,Q,hCJ,hS,hA,hP,hQ,hPl,hQr,hF,hdis,heval⟩ := hr
  exact ⟨n,A,C,J,F,P,Q,hCJ,hS,hA,hP,hQ,hPl,hQr,hF,hdis,fun X Y _ => heval X Y trivial⟩

theorem connected_interface (G : Finset (Fin p × Fin q)) (s k : ℕ)
    (hk : 0 < k) (hks : k < s) (hc : EdgeConnected G) (ht : InducedTriple G) :
    (Realizes G s k TwoMarks ↔ CoverAtMost G (max k (s-k) + 1)) ∧
    (Realizes G s k AllMarks ↔ CoverAtMost G (max k (s-k) + 1)) := by
  exact ⟨⟨necessary G s k hc ht, fun h => restrict_domain G s k (sufficient G s k hk hks h)⟩,
    ⟨fun h => necessary G s k hc ht (restrict_domain G s k h), sufficient G s k hk hks⟩⟩

theorem balanced_interface (G : Finset (Fin p × Fin q)) (t : ℕ) (ht : 0 < t)
    (hc : EdgeConnected G) (h₃ : InducedTriple G) :
    (Realizes G (2*t) t TwoMarks ↔ CoverAtMost G (t+1)) ∧
    (Realizes G (2*t) t AllMarks ↔ CoverAtMost G (t+1)) := by
  have hsub : 2*t-t = t := by omega
  simpa only [hsub,max_self] using connected_interface G (2*t) t ht (by omega) hc h₃

/-- One fooling-set edge in every row forces one rectangle per row. The row
stars give the converse even when the two vertex sets have different sizes. -/
theorem cover_of_fooling_set (G : Finset (Fin p × Fin q)) (f : Fin p → Fin q)
    (hedge : ∀ i, (i,f i) ∈ G)
    (hcross : ∀ i j, (i,f j) ∈ G → (j,f i) ∈ G → i = j) (b : ℕ) :
    CoverAtMost G b ↔ p ≤ b := by
  classical
  constructor
  · rintro ⟨r,hr,U,V,cover⟩
    have hdiag : ∀ i, ∃ h, i ∈ U h ∧ f i ∈ V h := fun i => (cover i _).1 (hedge i)
    choose witness hU hV using hdiag
    have hinj : Function.Injective witness := by
      intro i j h
      apply hcross
      · exact (cover i _).2 ⟨witness i,hU i,by simpa only [h] using hV j⟩
      · exact (cover j _).2 ⟨witness j,hU j,by simpa only [h] using hV i⟩
    have hc := Fintype.card_le_of_injective witness hinj
    simp only [Fintype.card_fin] at hc
    exact hc.trans hr
  · intro hb
    refine ⟨p,hb,fun i => {i},fun i => Finset.univ.filter (fun j => (i,j) ∈ G),?_⟩
    intro i j
    simp

/-- Any matching saturating the left vertices of a graph without a four-cycle
is a full fooling set. This gives an exact interface for the entire family. -/
theorem four_cycle_free_interface (G : Finset (Fin p × Fin q))
    (f : Fin p ↪ Fin q) (hedge : ∀ i, (i,f i) ∈ G)
    (h₄ : ∀ i i' j j', (i,j) ∈ G → (i,j') ∈ G → (i',j) ∈ G → (i',j') ∈ G →
      i = i' ∨ j = j')
    (hc : EdgeConnected G) (ht : InducedTriple G) (s k : ℕ) (hk : 0 < k) (hks : k < s) :
    (Realizes G s k TwoMarks ↔ p ≤ max k (s-k) + 1) ∧
    (Realizes G s k AllMarks ↔ p ≤ max k (s-k) + 1) := by
  have hcross : ∀ i j, (i,f j) ∈ G → (j,f i) ∈ G → i = j := by
    intro i j h₁ h₂
    exact (h₄ i j (f i) (f j) (hedge i) h₁ h₂ (hedge j)).elim id (fun h => f.injective h)
  have h := connected_interface G s k hk hks hc ht
  have he := cover_of_fooling_set G f hedge hcross (max k (s-k) + 1)
  exact ⟨h.1.trans he,h.2.trans he⟩

/-- Left vertex i is joined to right vertex i and its cyclic successor. -/
def CycleAdj {m : ℕ} (i j : Fin m) : Prop :=
  i.val = j.val ∨ j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0)

noncomputable def cycle (m : ℕ) : Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter fun e => CycleAdj e.1 e.2

private theorem mem_cycle {m : ℕ} {i j : Fin m} :
    (i,j) ∈ cycle m ↔ CycleAdj i j := by simp [cycle]

private theorem cycle_connected (m : ℕ) (hm : 0 < m) : EdgeConnected (cycle m) := by
  let z : Fin m := ⟨0,hm⟩
  let step (a b : Fin m) := ∃ c, (a,c) ∈ cycle m ∧ (b,c) ∈ cycle m
  have walk : ∀ a (ha : a < m),
      Relation.ReflTransGen step z ⟨a,ha⟩ ∧ Relation.ReflTransGen step ⟨a,ha⟩ z := by
    intro a
    induction a with
    | zero => intro h; exact ⟨.refl,.refl⟩
    | succ a ih =>
      intro ha
      have h₀ : a < m := by omega
      let l : Fin m := ⟨a,h₀⟩
      let r : Fin m := ⟨a+1,ha⟩
      obtain ⟨go,back⟩ := ih h₀
      have h₁ : (l,r) ∈ cycle m := mem_cycle.mpr (Or.inr (Or.inl rfl))
      have h₂ : (r,r) ∈ cycle m := mem_cycle.mpr (Or.inl rfl)
      exact ⟨go.tail ⟨r,h₁,h₂⟩, Relation.ReflTransGen.head ⟨r,h₂,h₁⟩ back⟩
  intro i j i' j' _ _
  exact (walk i.val i.isLt).2.trans (walk i'.val i'.isLt).1

private theorem cycle_triple (m : ℕ) (hm : 5 ≤ m) : InducedTriple (cycle m) := by
  let u : Fin 3 → Fin m := ![⟨0,by omega⟩,⟨1,by omega⟩,⟨3,by omega⟩]
  let v : Fin 3 → Fin m := ![⟨0,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩]
  refine ⟨u,v,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [u,v,mem_cycle,CycleAdj] <;> omega

theorem cycle_cover (m b : ℕ) (hm : 3 ≤ m) : CoverAtMost (cycle m) b ↔ m ≤ b := by
  apply cover_of_fooling_set (cycle m) id (fun i => mem_cycle.mpr (Or.inl rfl))
  intro i j hij hji
  have h₁ := mem_cycle.mp hij
  have h₂ := mem_cycle.mp hji
  change CycleAdj i j at h₁
  change CycleAdj j i at h₂
  apply Fin.ext
  rcases h₁ with he | he | ⟨he,hz⟩ <;> rcases h₂ with hf | hf | ⟨hf,hy⟩ <;> omega

theorem cycle_interface (m s k : ℕ) (hm : 5 ≤ m) (hk : 0 < k) (hks : k < s) :
    (Realizes (cycle m) s k TwoMarks ↔ m ≤ max k (s-k) + 1) ∧
    (Realizes (cycle m) s k AllMarks ↔ m ≤ max k (s-k) + 1) := by
  have h := connected_interface (cycle m) s k hk hks (cycle_connected m (by omega)) (cycle_triple m hm)
  exact ⟨h.1.trans (cycle_cover _ _ (by omega)), h.2.trans (cycle_cover _ _ (by omega))⟩

/-- In a balanced cut the exact minimum shared width is twice (m-1), for all
m at least five, whether the test is promised two marks or accepts all inputs. -/
theorem cycle_balanced (m t : ℕ) (hm : 5 ≤ m) :
    (Realizes (cycle m) (2*t) t TwoMarks ↔ m-1 ≤ t) ∧
    (Realizes (cycle m) (2*t) t AllMarks ↔ m-1 ≤ t) := by
  have hc := cycle_connected m (by omega)
  have ht := cycle_triple m hm
  have hsub : 2*t-t = t := by omega
  have lower (h : Realizes (cycle m) (2*t) t TwoMarks) : m-1 ≤ t := by
    have Hb := (cycle_cover m _ (by omega)).1 (necessary _ _ _ hc ht h)
    rw [hsub, max_self] at Hb
    omega
  have upper (h : m-1 ≤ t) : Realizes (cycle m) (2*t) t AllMarks := by
    apply sufficient _ _ _ (by omega) (by omega)
    apply (cycle_cover _ _ (by omega)).2
    rw [hsub, max_self]
    omega
  exact ⟨⟨lower,fun h => restrict_domain _ _ _ (upper h)⟩,
    ⟨fun h => lower (restrict_domain _ _ _ h),upper⟩⟩

end MatchingCuts

/-- The general criterion in the closed form used by the project verifier. -/
theorem PEqualNP.Research.ConnectedMatchingCuts :
∀ (p q s k : ℕ) (G : Finset (Fin p × Fin q)), 0 < k → k < s →
  (∀ i j i' j', (i,j) ∈ G → (i',j') ∈ G →
    Relation.ReflTransGen (fun a b => ∃ c, (a,c) ∈ G ∧ (b,c) ∈ G) i i') →
  (∃ (u : Fin 3 → Fin p) (v : Fin 3 → Fin q), ∀ i j, (u i,v j) ∈ G ↔ i = j) →
  let realizes := fun (domain : Finset (Fin p) → Finset (Fin q) → Prop) =>
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∃ (n : ℕ) (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
      (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n),
      let S := Finset.univ \ (C ∪ J)
      let L := A.product (C ∪ S)
      let R := (Finset.univ \ A).product (J ∪ S)
      Disjoint C J ∧ S.card = s ∧ A.card = C.card + k ∧ Function.Injective P ∧
      Function.Injective Q ∧ Finset.univ.image P ⊆ L ∧ Finset.univ.image Q ⊆ R ∧
      F ⊆ L ∪ R ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
      ∀ X Y, domain X Y →
        ((∃ a : Equiv.Perm (Fin n), ∀ i, (i,a i) ∈ F ∪ (X.image P ∪ Y.image Q)) ↔
          ∃ i ∈ X, ∃ j ∈ Y, (i,j) ∈ G)
  let cover := ∃ r ≤ max k (s-k) + 1,
    ∃ (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)),
      ∀ i j, (i,j) ∈ G ↔ ∃ h, i ∈ U h ∧ j ∈ V h
  (realizes (fun X Y => X.card + Y.card ≤ 2) ↔ cover) ∧
    (realizes (fun _ _ => True) ↔ cover) := by
  intro p q s k G hk hks hc ht
  exact MatchingCuts.connected_interface G s k hk hks hc ht
