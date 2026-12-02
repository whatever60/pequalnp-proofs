import Mathlib

/-! Bounds for three disjoint copies of the complete bipartite graph K₃,₃.
  Pant and Singh ask for the three-copy Pfaffian number in Section 5 of
  An Odd Pfaffian Number (arXiv 2609.22928v2). The local signature description
  and the two-copy lower bound are theirs. The weighted two-copy inequality,
  the three-copy count, and the forty-six-term construction are given below.
  The companion note in notes/three-copy-pfaffian.md gives the counting and
  polarization arguments. -/

namespace PEqualNP.Research.ThreeCopyPfaffian

-- The sixteen probes and their incidence design.
abbrev Label := Fin 16
abbrev Site := Fin 6

def signBit (a : Label) (j : ℕ) : ℤ := if a.val.testBit j then -1 else 1

def evenSign (a : Label) : Site → ℤ :=
  ![1,signBit a 0,signBit a 1,signBit a 2,signBit a 3,
    signBit a 0 * signBit a 1 * signBit a 2 * signBit a 3]

def oddSign (a : Label) (i : Site) : ℤ := if i = 5 then -evenSign a i else evenSign a i

def incidence (x a : Label) : ℤ :=
  let z := x.val ^^^ a.val
  if z = 15 then -1 else if z ∈ ([0,1,2,4,8] : List ℕ) then 1 else 0

def target (x : Label) : ℤ :=
  if x = 0 then 3 else if x.val ∈ ([7,11,13,14,15] : List ℕ) then -1 else 1

def block (a : Label) : Finset Label := Finset.univ.filter fun x => incidence x a ≠ 0

theorem in_block (x a : Label) : x ∈ block a ↔ incidence x a ≠ 0 := by simp [block]

theorem design_size : ∀ a, (block a).card = 6 := by decide +kernel
theorem design_symm : ∀ a x, x ∈ block a ↔ a ∈ block x := by decide +kernel
theorem design_inter : ∀ a b, (block a ∩ block b).card = if a = b then 6 else 2 := by decide +kernel

theorem sign_dot : ∀ x a, ∑ i, evenSign x i * oddSign a i = 4 * incidence x a := by decide +kernel
theorem sign_sum : ∀ x, ∑ i, evenSign x i = 2 * target x := by decide +kernel
theorem incidence_sign : ∀ x a, x ∈ block a → incidence x a = 1 ∨ incidence x a = -1 := by decide +kernel
theorem target_sign : ∀ x, x ≠ 0 → target x = 1 ∨ target x = -1 := by decide +kernel
theorem target_ne : ∀ x, target x ≠ 0 := by decide +kernel

variable {I : Type*} [DecidableEq I]

def active (T : Finset I) (a : I → Label) (x : Label) := T.filter fun i => x ∈ block (a i)

def copies (T : Finset I) (a : I → Label) (b : Label) := (T.filter fun i => a i = b).card

omit [DecidableEq I] in
theorem sum_active (T : Finset I) (a : I → Label) (X : Finset Label) :
    ∑ x ∈ X, (active T a x).card = ∑ i ∈ T, (X ∩ block (a i)).card := by
  classical
  simp only [active,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  congr 1

theorem sum_on_block (T : Finset I) (a : I → Label) (b : Label) :
    ∑ x ∈ block b, (active T a x).card = 2*T.card + 4*copies T a b := by
  rw [sum_active]
  simp only [design_inter]
  have eqn (i : I) : (if b = a i then 6 else 2 : ℕ) = 2 + 4*(if a i = b then 1 else 0) := by
    by_cases h : b = a i <;> simp [h,eq_comm]
  simp only [eqn,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.card_filter]
  simp [copies,Nat.mul_comm]

theorem sum_all (T : Finset I) (a : I → Label) :
    ∑ x, (active T a x).card = 6*T.card := by
  rw [sum_active]
  simp [design_size,Nat.mul_comm]

omit [DecidableEq I] in
theorem sum_copies (T : Finset I) (a : I → Label) (X : Finset Label) :
    ∑ b ∈ X, copies T a b = (T.filter fun i => a i ∈ X).card := by
  simp only [copies,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem union_bound (T : Finset I) (a : I → Label) :
    (T.biUnion fun i => block (a i)).card ≤ 4*T.card + 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hi]
    rcases T.eq_empty_or_nonempty with he | ⟨j,hj⟩
    · subst T
      simp [design_size]
    · have hsub : block (a i) ∩ block (a j) ⊆ block (a i) ∩ T.biUnion (fun h => block (a h)) :=
        Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.subset_biUnion_of_mem (fun h => block (a h)) hj)
      have h₁ := Finset.card_le_card hsub
      rw [design_inter] at h₁
      have h₂ := Finset.card_union_add_card_inter (block (a i)) (T.biUnion fun h => block (a h))
      rw [design_size] at h₂
      split at h₁ <;> omega

theorem private_point (T : Finset I) (a : I → Label) (h : T.card ≤ 3) :
    ∃ x : Label, x ≠ 0 ∧ ∀ i ∈ T, x ∉ block (a i) := by
  classical
  let Z := T.biUnion fun i => block (a i)
  have hb := union_bound T a
  have hh := Finset.card_insert_le (0 : Label) Z
  have hZ : insert 0 Z ≠ Finset.univ := by
    intro he
    rw [he] at hh
    simp only [Finset.card_univ,Fintype.card_fin] at hh
    change Z.card ≤ _ at hb
    omega
  have hex : ∃ x : Label, x ∉ insert 0 Z := by
    by_contra! hall
    exact hZ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨x,hx⟩ := hex
  simp only [Finset.mem_insert, not_or] at hx
  exact ⟨x,hx.1,fun i hi he => hx.2 (Finset.mem_biUnion.mpr ⟨i,hi,he⟩)⟩

-- Contraction of a tensor formula by a probe.
/-- Coefficientwise equality on the independent matching monomials. -/
def Formula (r : ℕ) (T : Finset I) (a : I → Fin r → Label) (c : I → ℝ) : Prop :=
  ∀ v : Fin r → Site, ∑ i ∈ T, c i * ∏ j, (oddSign (a i j) (v j) : ℝ) = 1

omit [DecidableEq I] in
theorem probe (T : Finset I) (a : I → Label) (w : I → ℝ)
    (rep : ∀ j, ∑ i ∈ T, w i * (oddSign (a i) j : ℝ) = 1) (x : Label) :
    ∑ i ∈ T, (2*w i) * (incidence x (a i) : ℝ) = target x := by
  have hdot (b : Label) : ∑ j, (evenSign x j : ℝ) * oddSign b j = 4 * (incidence x b : ℝ) := by
    exact_mod_cast sign_dot x b
  have hsum : ∑ j, (evenSign x j : ℝ) = 2 * (target x : ℝ) := by exact_mod_cast sign_sum x
  have h : ∑ i ∈ T, w i * (4 * (incidence x (a i) : ℝ)) = 2 * (target x : ℝ) := by
    simp_rw [← hdot,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hsum
    simp_rw [← mul_left_comm (evenSign x j : ℝ),← Finset.mul_sum,rep,mul_one]
  have h₂ : ∑ i ∈ T, w i * (4 * (incidence x (a i) : ℝ)) =
      2 * ∑ i ∈ T, (2*w i) * (incidence x (a i) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem slice {r : ℕ} {T : Finset I} {a : I → Fin (r+1) → Label} {c : I → ℝ}
    (rep : Formula (r+1) T a c) (x : Label) :
    Formula r (active T (fun i => a i 0) x) (fun i j => a i j.succ)
      (fun i => 2 * c i * incidence x (a i 0) / target x) := by
  intro v
  let g (i : I) : ℝ := c i * ∏ j : Fin r, (oddSign (a i j.succ) (v j) : ℝ)
  have he (j : Site) : ∑ i ∈ T, g i * (oddSign (a i 0) j : ℝ) = 1 := by
    simpa only [g,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,mul_comm,mul_left_comm]
      using rep (Fin.cons j v)
  have hp := probe T (fun i => a i 0) g he x
  have hx : (target x : ℝ) ≠ 0 := by exact_mod_cast target_ne x
  have hpr : ∑ i ∈ T, (2*g i) * (incidence x (a i 0) : ℝ) / target x = 1 := by
    rw [← Finset.sum_div,hp,div_self hx]
  rw [← hpr,active,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with h
  · dsimp [g]
    ring
  · have h0 := not_ne_iff.mp (fun hz => h ((in_block _ _).2 hz))
    simp [h0]

theorem one_probe {T : Finset I} {a : I → Fin 1 → Label} {c : I → ℝ}
    (rep : Formula 1 T a c) (x : Label) :
    ∑ i ∈ T, (2*c i) * (incidence x (a i 0) : ℝ) = target x := by
  apply probe
  intro j
  simpa only [Fin.prod_univ_one] using rep (fun _ => j)

theorem one_lower {T : Finset I} {a : I → Fin 1 → Label} {c : I → ℝ}
    (rep : Formula 1 T a c) : 4 ≤ T.card := by
  by_contra! h
  obtain ⟨x,_,hx⟩ := private_point T (fun i => a i 0) (by omega)
  have hz := one_probe rep x
  have he : ∀ i ∈ T, incidence x (a i 0) = 0 := fun i hi =>
    not_ne_iff.mp fun hne => hx i hi ((in_block _ _).2 hne)
  rw [Finset.sum_eq_zero (fun i hi => by rw [he i hi]; simp)] at hz
  exact (target_ne x) (by exact_mod_cast hz.symm)

theorem four_heavy {T : Finset I} {a : I → Fin 1 → Label} {c : I → ℝ}
    (rep : Formula 1 T a c) (hT : T.card = 4) :
    (active T (fun i => a i 0) 0).card = 3 := by
  classical
  have coeff (i : I) (hi : i ∈ T) : 2*c i = 1 ∨ 2*c i = -1 := by
    obtain ⟨x,hx,hn⟩ := private_point (T.erase i) (fun i => a i 0)
      (by rw [Finset.card_erase_of_mem hi,hT])
    have h := one_probe rep x
    rw [Finset.sum_eq_single_of_mem i hi (by
      intro j hj hji
      have h0 := not_ne_iff.mp fun hz => hn j (Finset.mem_erase.mpr ⟨hji,hj⟩) ((in_block _ _).2 hz)
      simp [h0])] at h
    have hs : x ∈ block (a i 0) := by
      apply (in_block _ _).2
      intro h0
      rw [h0,Int.cast_zero,mul_zero] at h
      exact target_ne x (by exact_mod_cast h.symm)
    rcases incidence_sign x (a i 0) hs with he | he <;>
      rcases target_sign x hx with ht | ht <;> simp [he,ht] at h <;> first | left; linarith | right; linarith
  let Y := active T (fun i => a i 0) 0
  let val := fun i => (2*c i) * (incidence 0 (a i 0) : ℝ)
  have hs : ∑ i ∈ Y, val i = 3 := by
    rw [show (3 : ℝ) = (target 0 : ℝ) by norm_num [target], ← one_probe rep 0]
    apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _)
    · intro i hi
      have hn : 0 ∉ block (a i 0) := by
        have := (Finset.mem_sdiff.mp hi).2
        simpa [Y,active,(Finset.mem_sdiff.mp hi).1] using this
      have h0 := not_ne_iff.mp fun h => hn ((in_block _ _).2 h)
      simp [h0]
    · intros; rfl
  have hv : ∀ i ∈ Y, val i = 1 ∨ val i = -1 := by
    intro i hi
    obtain ⟨hiT,hib⟩ := Finset.mem_filter.mp hi
    rcases coeff i hiT with h | h <;> rcases incidence_sign 0 (a i 0) hib with g | g <;> simp [val,h,g]
  have heq (i : I) (hi : i ∈ Y) : val i = 2 * (if val i = 1 then 1 else 0) - (1 : ℝ) := by
    rcases hv i hi with he | he <;> norm_num [he]
  rw [Finset.sum_congr rfl heq,Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  have hcount : (∑ i ∈ Y, if val i = 1 then (1 : ℝ) else 0) = ((Y.filter fun i => val i = 1).card : ℝ) := by
    simp
  rw [hcount] at hs
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hs
  have hn : 2*(Y.filter fun i => val i = 1).card = Y.card+3 := by
    exact_mod_cast (show (2 : ℝ)*((Y.filter fun i => val i = 1).card : ℝ) = Y.card+3 by linarith)
  have hle := Finset.card_le_card (show Y ⊆ T from Finset.filter_subset _ _)
  have hge := Finset.card_le_card (Finset.filter_subset (fun i => val i = 1) Y)
  change Y.card = 3
  omega

-- The two-copy base case.
theorem sum_floor {J : Type*} (U : Finset J) (f : J → ℕ) (m : ℕ)
    (h : ∀ u ∈ U, m ≤ f u) : U.card*m ≤ ∑ u ∈ U, f u := by
  simpa using (Finset.sum_le_sum h)

theorem floor_at {J : Type*} [DecidableEq J] (U : Finset J) (f : J → ℕ)
    (m : ℕ) (h : ∀ u ∈ U, m ≤ f u) {z : J} (hz : z ∈ U) :
    (U.card-1)*m + f z ≤ ∑ u ∈ U, f u := by
  have hh := sum_floor (U.erase z) f m (fun u hu => h u (Finset.mem_of_mem_erase hu))
  rw [Finset.card_erase_of_mem hz] at hh
  rw [← Finset.sum_erase_add U f hz]
  omega

omit [DecidableEq I] in
theorem swap_two {T : Finset I} {a : I → Fin 2 → Label} {c : I → ℝ}
    (rep : Formula 2 T a c) : Formula 2 T (fun i j => a i (1-j)) c := by
  intro v
  have h := rep ![v 1,v 0]
  simpa [Fin.prod_univ_two,mul_comm] using h

omit [DecidableEq I] in
theorem unused {T : Finset I} (a : I → Label) (h : T.card < 16) :
    ∃ b : Label, ∀ i ∈ T, a i ≠ b := by
  by_contra! hn
  have hh : T.image a = Finset.univ := Finset.eq_univ_iff_forall.mpr
    (fun b => by obtain ⟨i,hi,he⟩ := hn b; exact Finset.mem_image.mpr ⟨i,hi,he⟩)
  have hle := Finset.card_image_le (f := a) (s := T)
  rw [hh] at hle
  simp only [Finset.card_univ,Fintype.card_fin] at hle
  omega

theorem on_unused (T : Finset I) (a : I → Label) (b : Label) (hn : ∀ i ∈ T, a i ≠ b) :
    ∑ x ∈ block b, (active T a x).card = 2*T.card := by
  have he : copies T a b = 0 := by
    simp only [copies,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun _ hi => hn _ hi
  simp only [sum_on_block,he,Nat.mul_zero,Nat.add_zero]

/-- The two-copy base is Pant and Singh's unused-block and private-point argument. -/
theorem two_lower {T : Finset I} {a : I → Fin 2 → Label} {c : I → ℝ}
    (rep : Formula 2 T a c) : 13 ≤ T.card := by
  classical
  by_contra! hsmall
  let L (i : I) := a i 0
  let R (i : I) := a i 1
  have leftMin (x : Label) : 4 ≤ (active T L x).card := one_lower (slice rep x)
  have rightMin (x : Label) : 4 ≤ (active T R x).card := by
    simpa [R] using one_lower (slice (swap_two rep) x)
  obtain ⟨b,hb⟩ := unused L (by omega : T.card < 16)
  have hsum := on_unused T L b hb
  have hmin := sum_floor (block b) (fun x => (active T L x).card) 4 (fun x _ => leftMin x)
  rw [design_size] at hmin
  have hT : T.card = 12 := by omega
  have hfour (z : Label) (hz : z ∈ block b) : (active T L z).card = 4 := by
    have hh := floor_at (block b) (fun x => (active T L x).card) 4 (fun x _ => leftMin x) hz
    rw [design_size] at hh
    have := leftMin z
    omega
  let H := active T R 0
  have hpart (z : Label) (hz : z ∈ block b) : (active H L z).card = 3 := by
    have hh := four_heavy (slice rep z) (hfour z hz)
    have he : active H L z = active (active T L z) R 0 := by
      ext i
      simp [H,active,and_assoc,and_comm,and_left_comm]
    exact he ▸ hh
  have hH := on_unused H L b (fun i hi => hb i (Finset.mem_filter.mp hi).1)
  rw [Finset.sum_congr rfl hpart] at hH
  simp only [Finset.sum_const,design_size,nsmul_eq_mul] at hH
  have hnine : H.card = 9 := by omega
  have hdeg : ∑ d ∈ block 0, copies T R d = H.card := by
    rw [sum_copies]
    congr 1
    ext i
    simp [H,active,design_symm 0]
  have hlight : ∃ d ∈ block 0, copies T R d ≤ 1 := by
    by_contra! hall
    have hh := sum_floor (block 0) (copies T R) 2 (fun i hi => by have := hall i hi; omega)
    rw [design_size] at hh
    omega
  obtain ⟨d,hd,hcount⟩ := hlight
  have hd' := (design_symm 0 d).1 hd
  have hl := floor_at (block d) (fun x => (active T R x).card) 4 (fun x _ => rightMin x) hd'
  rw [design_size,sum_on_block] at hl
  change H.card = 9 at hnine
  change (_:ℕ) + H.card ≤ _ at hl
  omega

-- Weighted slice inequalities and the three-copy obstruction.
omit [DecidableEq I] in
theorem zero_lower {T : Finset I} {a : I → Fin 0 → Label} {c : I → ℝ}
    (rep : Formula 0 T a c) : 1 ≤ T.card := by
  by_contra! h
  have he := Finset.card_eq_zero.mp (by omega : T.card = 0)
  have hh := rep (fun i => i.elim0)
  simp [he] at hh

omit [DecidableEq I] in
theorem exchange {r : ℕ} {T : Finset I} {a : I → Fin r → Label} {c : I → ℝ}
    (rep : Formula r T a c) (p : Equiv.Perm (Fin r)) : Formula r T (fun i j => a i (p j)) c := by
  intro v
  have h := rep (fun j => v (p.symm j))
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simpa using Equiv.prod_comp p (fun j => (oddSign (a i j) (v (p.symm j)) : ℝ))

theorem one_tradeoff {T : Finset I} {a : I → Fin 1 → Label} {c : I → ℝ}
    (rep : Formula 1 T a c) : 11 ≤ 2*T.card + (active T (fun i => a i 0) 0).card := by
  have hmin := one_lower rep
  by_cases he : T.card = 4
  · have hh := four_heavy rep he
    omega
  · have hh := zero_lower (slice rep 0)
    omega

-- A weighted version of the two-block lower bound. It carries extra information
-- to the next tensor power when a slice has thirteen or fourteen terms.
set_option maxHeartbeats 1000000 in
theorem two_tradeoff {T : Finset I} {a : I → Fin 2 → Label} {c : I → ℝ}
    (rep : Formula 2 T a c) : 33 ≤ 2*T.card + (active T (fun i => a i 1) 0).card := by
  classical
  let L (i : I) := a i 0
  let R (i : I) := a i 1
  let H := active T R 0
  have hmin : 4 ≤ H.card := by simpa [H,R] using one_lower (slice (swap_two rep) 0)
  by_cases hlarge : 15 ≤ T.card
  · change 33 ≤ 2*T.card+H.card
    omega
  obtain ⟨b,hb⟩ := unused L (by omega : T.card < 16)
  have hsum := on_unused T L b hb
  have hsH := on_unused H L b (fun i hi => hb i (Finset.mem_filter.mp hi).1)
  have localBound (x : Label) : 11 ≤ (active H L x).card + 2*(active T L x).card := by
    have comm : active H L x = active (active T L x) R 0 := by
      ext i; simp [H,active,and_assoc,and_comm,and_left_comm]
    have hh := one_tradeoff (slice rep x)
    change 11 ≤ 2*(active T L x).card + (active (active T L x) R 0).card at hh
    rw [← comm] at hh
    omega
  have h := sum_floor (block b) (fun x => (active H L x).card + 2*(active T L x).card) 11
    (fun x _ => localBound x)
  rw [design_size,Finset.sum_add_distrib,← Finset.mul_sum,hsH,hsum] at h
  change 33 ≤ 2*T.card+H.card
  omega

set_option maxHeartbeats 1000000 in
theorem heavy_total {T : Finset I} {a : I → Fin 3 → Label} {c : I → ℝ}
    (rep : Formula 3 T a c) : 88 ≤ 2*T.card + (active T (fun i => a i 2) 0).card := by
  let L (i : I) := a i 0
  let R (i : I) := a i 2
  let H := active T R 0
  have hloc (x : Label) : 33 ≤ (active H L x).card + 2*(active T L x).card := by
    have e : active H L x = active (active T L x) R 0 := by
      ext i; simp [H,active,and_assoc,and_left_comm,and_comm]
    have hh := two_tradeoff (slice rep x)
    change 33 ≤ 2*(active T L x).card + (active (active T L x) R 0).card at hh
    rw [← e] at hh
    omega
  have h := sum_floor Finset.univ (fun x => (active H L x).card+2*(active T L x).card) 33
    (fun x _ => hloc x)
  rw [Finset.card_univ,Fintype.card_fin,Finset.sum_add_distrib,← Finset.mul_sum,sum_all,sum_all] at h
  change 88 ≤ 2*T.card+H.card
  omega

theorem degree_cap {T : Finset I} {a : I → Fin 3 → Label} {c : I → ℝ}
    (rep : Formula 3 T a c) (hsmall : T.card ≤ 36) (x : Label) :
    (active T (fun i => a i 0) x).card ≤ 16 := by
  let L (i : I) := a i 0
  have hm (b : Label) : 2 ≤ copies T L b := by
    have h := sum_floor (block b) (fun y => (active T L y).card) 13
      (fun y _ => two_lower (slice rep y))
    rw [design_size,sum_on_block] at h
    omega
  have hout := sum_floor (Finset.univ \ block x) (copies T L) 2 (fun b _ => hm b)
  rw [Finset.card_univ_sdiff,design_size,Fintype.card_fin] at hout
  have hsum := Finset.sum_sdiff (f := copies T L) (Finset.subset_univ (block x))
  have hall : ∑ b, copies T L b = T.card := by simpa using sum_copies T L Finset.univ
  have hin : ∑ b ∈ block x, copies T L b = (active T L x).card := by
    rw [sum_copies]
    congr 1
    ext i; simp [active,design_symm x]
  rw [hall,hin] at hsum
  change (active T L x).card ≤ 16
  omega

set_option maxHeartbeats 1000000 in
/-- A putative 36-term formula forces sixteen heavy terms on each end.
Contracting at both heavy probes leaves a one-block formula with at least four
terms, exceeding the available incidence budget. -/
theorem triple_lower {T : Finset I} {a : I → Fin 3 → Label} {c : I → ℝ}
    (rep : Formula 3 T a c) : 37 ≤ T.card := by
  classical
  by_contra! hn
  let L (i : I) := a i 0
  let R (i : I) := a i 2
  let H := active T R 0
  let score (x : Label) := (active H L x).card + 2*(active T L x).card
  have rev := exchange rep (Equiv.swap 0 2)
  have cap : H.card ≤ 16 := by simpa [H,R] using degree_cap rev (by omega) 0
  have heavy : 88 ≤ 2*T.card + (active T L 0).card := by simpa [L] using heavy_total rev
  have commute (x : Label) : active H L x = active (active T L x) R 0 := by
    ext i; simp [H,active,and_left_comm,and_comm,and_assoc]
  have hlocal (x : Label) : 33 ≤ score x := by
    dsimp only [score]
    have hh := two_tradeoff (slice rep x)
    change 33 ≤ 2*(active T L x).card + (active (active T L x) R 0).card at hh
    rw [← commute] at hh
    omega
  have hpair : 4 ≤ (active H L 0).card := by
    rw [commute]
    simpa [R,L] using one_lower (slice (swap_two (slice rep 0)) 0)
  have hscore : 36 ≤ score 0 := by dsimp [score]; omega
  have hsum := floor_at Finset.univ score 33 (fun x _ => hlocal x) (Finset.mem_univ (0 : Label))
  simp only [Finset.card_univ,Fintype.card_fin] at hsum
  have heq : ∑ x, score x = 6*H.card + 2*(6*T.card) := by
    simp only [score,Finset.sum_add_distrib,← Finset.mul_sum,sum_all]
  rw [heq] at hsum
  omega

-- From coefficient vectors to independently weighted bipartite graphs.
abbrev Pos := Fin 3
abbrev Signing := Pos → Pos → Bool
abbrev Board := Matrix Pos Pos ℝ

def patterns : Site → Equiv.Perm Pos := ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
  Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

theorem patterns_bij : Function.Bijective patterns := by
  constructor
  · decide +kernel
  · have hi : Function.Injective patterns := by decide +kernel
    apply (Fintype.bijective_iff_injective_and_card patterns).2 (And.intro hi ?_) |>.2
    simp [Fintype.card_perm,Nat.factorial]

def parity : Site → ℤ := ![1,-1,-1,-1,1,1]

theorem pattern_sign (i : Site) : (Equiv.Perm.sign (patterns i) : ℤ) = parity i := by
  fin_cases i <;> norm_num [patterns,parity,Equiv.Perm.sign_swap]

def bitSign (b : Bool) : ℤ := if b then -1 else 1

def raw (s : Signing) (i : Site) : ℤ :=
  parity i * ∏ j, bitSign (s (patterns i j) j)

def monomial (W : Board) (i : Site) : ℝ := ∏ j, W (patterns i j) j

def signed (s : Signing) (W : Board) : Board := fun i j => bitSign (s i j) * W i j

theorem permanent_expand (W : Board) : W.permanent = ∑ i, monomial W i := by
  let eqv := Equiv.ofBijective patterns patterns_bij
  exact (eqv.sum_comp (fun p : Equiv.Perm Pos => ∏ j, W (p j) j)).symm

theorem determinant_expand (s : Signing) (W : Board) :
    (signed s W).det = ∑ i, (raw s i : ℝ) * monomial W i := by
  rw [Matrix.det_apply']
  let eqv := Equiv.ofBijective patterns patterns_bij
  rw [← eqv.sum_comp (fun p : Equiv.Perm Pos =>
    ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ j, signed s W (p j) j)]
  apply Finset.sum_congr rfl
  intro i _
  change ((Equiv.Perm.sign (patterns i) : ℤ) : ℝ) * _ = _
  simp [pattern_sign, signed, raw, monomial, Finset.prod_mul_distrib, mul_assoc,eqv]

def matchingInput (i : Site) : Board := fun r j => if r = patterns i j then 1 else 0

theorem on_matching (i j : Site) : monomial (matchingInput i) j = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j; simp [matchingInput,monomial]
  · simp only [h, ↓reduceIte]
    obtain ⟨k,hk⟩ : ∃ k, patterns j k ≠ patterns i k := by
      by_contra! hh
      exact h (patterns_bij.1 (Equiv.ext hh)).symm
    exact Finset.prod_eq_zero (f := fun k => matchingInput i (patterns j k) k)
      (Finset.mem_univ k) (by simp [matchingInput,hk])

theorem permanent_matching (i : Site) : (matchingInput i).permanent = 1 := by
  simp [permanent_expand,on_matching]

theorem det_matching (i : Site) (s : Signing) : (signed s (matchingInput i)).det = raw s i := by
  classical
  simp [determinant_expand,on_matching]

-- On a matching, changing signs of cells gives exactly the odd sign vectors,
-- up to an overall sign. Only the six fixed local monomials enter this step.
def rawBits (s : Signing) (j : Site) := decide (raw s j = -1)

theorem raw_parity (s : Signing) : ∏ j, raw s j = -1 := by
  revert s
  decide +kernel

theorem raw_is_sign (s : Signing) (j : Site) : raw s j = bitSign (rawBits s j) := by
  have hlocal (k : Pos) : bitSign (s (patterns j k) k) = 1 ∨ bitSign (s (patterns j k) k) = -1 := by
    cases s (patterns j k) k <;> decide
  have hp := (show ∀ k, parity k = 1 ∨ parity k = -1 by decide) j
  have h : raw s j = 1 ∨ raw s j = -1 := by
    unfold raw
    rcases hp with hp | hp <;> rcases hlocal 0 with e0 | e0 <;>
      rcases hlocal 1 with e1 | e1 <;> rcases hlocal 2 with e2 | e2 <;>
      simp [hp, Fin.prod_univ_three,e0,e1,e2]
  rcases h with h | h <;> simp [rawBits,bitSign,h]

theorem odd_complete : ∀ b : Site → Bool, (∏ j, bitSign (b j)) = -1 →
    ∃ (a : Label) (flip : Bool), ∀ j, bitSign (b j) = bitSign flip * oddSign a j := by decide +kernel

theorem normalize (s : Signing) :
    ∃ (a : Label) (flip : Bool), ∀ j, raw s j = bitSign flip * oddSign a j := by
  obtain ⟨a,b,h⟩ := odd_complete (rawBits s) (by simpa only [← raw_is_sign] using raw_parity s)
  exact ⟨a,b,fun j => (raw_is_sign s j).trans (h j)⟩

/-- Exact recovery for arbitrary, independently weighted three-by-three blocks. -/
def Recovers {I : Type*} (r : ℕ) (T : Finset I) (s : I → Fin r → Signing) (c : I → ℝ) : Prop :=
  ∀ W : Fin r → Board, ∑ i ∈ T, c i * ∏ j, (signed (s i j) (W j)).det = ∏ j, (W j).permanent

theorem graph_to_formula {I : Type*} {r : ℕ} {T : Finset I} {s : I → Fin r → Signing} {c : I → ℝ}
    (h : Recovers r T s c) : ∃ (a : I → Fin r → Label) (c' : I → ℝ), Formula r T a c' := by
  classical
  choose a flip good using fun i j => normalize (s i j)
  refine ⟨a,fun i => c i * ∏ j, (bitSign (flip i j) : ℝ),?_⟩
  intro v
  have hh := h (fun j => matchingInput (v j))
  simpa only [det_matching, permanent_matching, good,Int.cast_mul,Finset.prod_mul_distrib,
    Finset.prod_const_one,mul_assoc] using hh

theorem graph_lower {I : Type*} [DecidableEq I] (T : Finset I) (s : I → Fin 3 → Signing) (c : I → ℝ)
    (h : Recovers 3 T s c) : 37 ≤ T.card := by
  obtain ⟨_,_,hr⟩ := graph_to_formula h
  exact triple_lower hr

theorem propagated_lower {I : Type*} [DecidableEq I] (t : ℕ) (T : Finset I)
    (a : I → Fin (t+3) → Label) (c : I → ℝ) (h : Formula (t+3) T a c) :
    16^t*37 ≤ 6^t*T.card := by
  induction t generalizing T c with
  | zero => simpa using triple_lower h
  | succ t ih =>
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset Label))
      (fun x _ => ih _ _ _ (slice h x))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum,sum_all] at hs
    simp only [pow_succ]
    convert hs using 1 <;> ring

theorem lift_formula {I : Type*} {r : ℕ} {T : Finset I} {a : I → Fin r → Label} {c : I → ℝ}
    (makes : Label → Signing) (hm : ∀ b j, raw (makes b) j = oddSign b j)
    (h : Formula r T a c) : Recovers r T (fun i j => makes (a i j)) c := by
  classical
  intro W
  simp only [determinant_expand,permanent_expand,hm,Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.prod_mul_distrib,← mul_assoc]
  rw [← Finset.sum_mul,h,one_mul]

/-- The cubic whose polarization gives the forty-six-term construction. -/
theorem cubic_certificate {K : Type*} [CommRing K] (x₀ x₁ x₂ x₃ x₄ x₅ : K) :
    let L := x₀ + x₁ + x₂ + x₃ + x₄ + x₅
    let u := fun x => L - 2*x
    let p := u x₀
    let r := u x₁
    let b := u x₂
    let d := u x₃
    let e := u x₄
    let z := u x₅
    let q := L - 2*(x₂+x₃+x₄)
    let w := fun x y => L - 2*(x+y+x₅)
    8*L^3 = -3*z^2*q - 3*z*q^2 - q^3 + 3*z*(b^2+d^2+e^2) +
      3*z*(p^2+r^2) + 6*b*d*e + 6*q*p*r + 3*p*r*(p+r) -
      (w x₀ x₂ ^ 3 + w x₀ x₃ ^ 3 + w x₀ x₄ ^ 3 +
       w x₁ x₂ ^ 3 + w x₁ x₃ ^ 3 + w x₁ x₄ ^ 3) := by
  dsimp only
  ring

-- Cell (i,j) uses bit 3*i+j. These sixteen local signings realize all
-- normalized signatures in the order used by the proof.
def makeSigning (a : Label) (i j : Pos) : Bool :=
  let m : Label → ℕ := ![491, 489, 485, 487, 500, 502, 506, 504, 481, 483, 495, 493, 510, 508, 496, 498]
  (m a).testBit (3*i.val+j.val)

theorem makes_odd : ∀ a j, raw (makeSigning a) j = oddSign a j := by decide +kernel

-- The numerator of each coefficient is an integer and the common denominator
-- is eight. Sites and signatures are zero-indexed.
def terms : Fin 46 → ℤ × (Fin 3 → Label) := ![
  (-1, ![0, 0, 14]),
  (1, ![0, 8, 8]),
  (1, ![0, 4, 4]),
  (1, ![0, 2, 2]),
  (-1, ![0, 14, 0]),
  (-1, ![0, 14, 14]),
  (1, ![0, 1, 1]),
  (1, ![0, 15, 15]),
  (1, ![8, 0, 8]),
  (1, ![8, 8, 0]),
  (1, ![8, 4, 2]),
  (1, ![8, 2, 4]),
  (1, ![4, 0, 4]),
  (1, ![4, 8, 2]),
  (1, ![4, 4, 0]),
  (1, ![4, 2, 8]),
  (1, ![2, 0, 2]),
  (1, ![2, 8, 4]),
  (1, ![2, 4, 8]),
  (1, ![2, 2, 0]),
  (-1, ![14, 0, 0]),
  (-1, ![14, 0, 14]),
  (-1, ![14, 14, 0]),
  (-1, ![14, 14, 14]),
  (-1, ![14, 1, 15]),
  (-1, ![14, 15, 1]),
  (1, ![1, 0, 1]),
  (-1, ![1, 14, 15]),
  (1, ![1, 1, 0]),
  (-1, ![1, 1, 15]),
  (-1, ![1, 15, 14]),
  (-1, ![1, 15, 1]),
  (1, ![1, 15, 15]),
  (-1, ![9, 9, 9]),
  (-1, ![5, 5, 5]),
  (1, ![13, 13, 13]),
  (-1, ![3, 3, 3]),
  (1, ![11, 11, 11]),
  (1, ![7, 7, 7]),
  (1, ![15, 0, 15]),
  (-1, ![15, 14, 1]),
  (-1, ![15, 1, 14]),
  (-1, ![15, 1, 1]),
  (1, ![15, 1, 15]),
  (1, ![15, 15, 0]),
  (1, ![15, 15, 1])]

set_option maxHeartbeats 1000000 in
theorem certificate : ∀ i j k : Site,
    ∑ t, (terms t).1 * oddSign ((terms t).2 0) i * oddSign ((terms t).2 1) j *
      oddSign ((terms t).2 2) k = 8 := by decide +kernel

theorem formula46 : Formula 3 Finset.univ (fun t => (terms t).2)
    (fun t => (terms t).1 / (8 : ℝ)) := by
  intro v
  have h : ∑ t, ((terms t).1 : ℝ) * oddSign ((terms t).2 0) (v 0) *
      oddSign ((terms t).2 1) (v 1) * oddSign ((terms t).2 2) (v 2) = 8 := by
    exact_mod_cast certificate (v 0) (v 1) (v 2)
  simp only [Fin.prod_univ_three]
  calc
    _ = (∑ t, ((terms t).1 : ℝ) * oddSign ((terms t).2 0) (v 0) *
        oddSign ((terms t).2 1) (v 1) * oddSign ((terms t).2 2) (v 2)) / 8 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = 1 := by rw [h]; norm_num

theorem graph_upper : ∃ (s : Fin 46 → Fin 3 → Signing) (c : Fin 46 → ℝ),
    Recovers 3 Finset.univ s c :=
  ⟨_, _, lift_formula makeSigning makes_odd formula46⟩

/-- A product of t independently weighted three-copy instances uses at most
46^t signed determinants on the resulting disjoint union. -/
theorem tensor_power (t : ℕ) :
    ∃ (s : (Fin t → Fin 46) → Fin t → Fin 3 → Signing) (c : (Fin t → Fin 46) → ℝ),
    Fintype.card (Fin t → Fin 46) = 46^t ∧
    ∀ W : Fin t → Fin 3 → Board,
      ∑ v, c v * ∏ j, ∏ k, (signed (s v j k) (W j k)).det =
        ∏ j, ∏ k, (W j k).permanent := by
  classical
  obtain ⟨s,c,h⟩ := graph_upper
  refine ⟨fun v j k => s (v j) k, fun v => ∏ j, c (v j), by simp, ?_⟩
  intro W
  have he (j : Fin t) := h (W j)
  simp_rw [← he,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact (Finset.prod_mul_distrib).symm

end PEqualNP.Research.ThreeCopyPfaffian

open PEqualNP.Research.ThreeCopyPfaffian

theorem PEqualNP.Research.ThreeCopyPfaffian :
  let valid := fun k : ℕ =>
    ∃ (s : Fin k → Fin 3 → Fin 3 → Fin 3 → Bool) (c : Fin k → ℝ),
      ∀ W : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ,
        (∑ i, c i * ∏ j, (Matrix.of fun x y =>
          if s i j x y then -(W j x y) else W j x y).det) =
          ∏ j, (W j).permanent
  (∀ k, valid k → 37 ≤ k) ∧ valid 46 := by
  intro valid
  have hs (s : Signing) (W : Board) : signed s W = Matrix.of (fun x y =>
      if s x y then -(W x y) else W x y) := by
    ext x y
    cases h : s x y <;> simp [signed, bitSign, h]
  have hv (k : ℕ) : valid k ↔
      ∃ (s : Fin k → Fin 3 → Signing) (c : Fin k → ℝ), Recovers 3 Finset.univ s c := by
    simp only [valid, Recovers, hs]
  refine ⟨?_, (hv 46).2 graph_upper⟩
  intro k hk
  obtain ⟨s,c,h⟩ := (hv k).1 hk
  simpa using graph_lower Finset.univ s c h
