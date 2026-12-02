import PEqualNP.Research.GateCost

/-! # Reverse accumulation over the Boolean semiring

Each binary gate has one coefficient for each incoming edge. The reverse pass
computes all input adjoints. If ANDs are free and an OR costs one, the additional
OR count plus the number of distinct inputs reached is at most one plus the
number of gates above them. Each incoming edge is processed separately even
when the two input positions read the same wire.
-/

namespace ReverseLinearFlow
open PEqualNP CircuitLowerBounds PEqualNP.Outside.L_meta_1943.Base
open Finset WeightedCircuit
open scoped Classical

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool
abbrev Lift (n : ℕ) (G H : List Gate) := ∀ f, Has n G f → Has n H f

theorem mult_free {n : ℕ} (G : List Gate) (wf : WFX n G) (f h : Fn n)
    (hf : Good n G f) (hh : Good n G h) :
    ∃ H, WFX n H ∧ cost 0 H ≤ cost 0 G ∧ Lift n G H ∧ Good n H (fun x => f x && h x) := by
  rcases hh with zero | unit | hh
  · refine ⟨G,wf,le_rfl,fun _ g => g,Or.inl ?_⟩
    simp [zero]
  · refine ⟨G,wf,le_rfl,fun _ g => g,?_⟩
    simpa only [unit,Bool.and_true] using hf
  · simpa only [Nat.add_zero] using combine_and 0 n G wf f h hf hh

structure Flow (n : ℕ) where
  inputs : ℕ
  gates : ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → Fn n
  e : ℕ → Fn n
  earlier : ∀ j<gates, a j < inputs+j ∧ b j < inputs+j

namespace Flow
variable {n : ℕ} (P : Flow n)

def summands (x : Fin n → Bool) (D : ℕ → Prop) (j : ℕ) :=
  (P.c j x=true ∧ D (P.a j)) ∨ (P.e j x=true ∧ D (P.b j))

structure Bag (n : ℕ) where
  keys : Finset ℕ
  value : ℕ → Fn n

namespace Bag
variable (B : Bag n)

def active (x : Fin n → Bool) (D : ℕ → Prop) := ∃ w∈B.keys, B.value w x=true ∧ D w

def represents (G : List Gate) := ∀ w∈B.keys, Good n G (B.value w)

def drop (w : ℕ) : Bag n := ⟨B.keys.erase w,B.value⟩

def push (a : ℕ) (h : Fn n) : Bag n :=
  ⟨insert a B.keys,fun w => if w=a then if a∈B.keys then (fun x => B.value a x || h x) else h else B.value w⟩

theorem active_push (a : ℕ) (h : Fn n) (x : Fin n → Bool) (D : ℕ → Prop) :
    (B.push a h).active x D ↔ B.active x D ∨ (h x=true ∧ D a) := by
  classical
  by_cases present : a∈B.keys
  · simp only [active,push,ite_eq_left present,mem_insert]
    constructor
    · rintro ⟨w,eq | inB,pos,hit⟩
      · subst w
        rw [ite_eq_left (rfl : a=a)] at pos
        rw [Bool.or_eq_true] at pos
        rcases pos with pos | pos
        · exact Or.inl ⟨a,present,pos,hit⟩
        · exact Or.inr ⟨pos,hit⟩
      · by_cases eq : w=a
        · subst w
          rw [ite_eq_left (rfl : a=a)] at pos
          rw [Bool.or_eq_true] at pos
          rcases pos with pos | pos
          · exact Or.inl ⟨a,present,pos,hit⟩
          · exact Or.inr ⟨pos,hit⟩
        · exact Or.inl ⟨w,inB,by simpa [eq] using pos,hit⟩
    · rintro (⟨w,inB,pos,hit⟩ | ⟨pos,hit⟩)
      · refine ⟨w,Or.inr inB,?_,hit⟩
        by_cases eq : w=a
        · subst w
          simp [pos]
        · simp [eq,pos]
      · exact ⟨a,Or.inl rfl,by simp [pos],hit⟩
  · simp only [active,push,ite_eq_right present,mem_insert]
    constructor
    · rintro ⟨w,eq | inB,pos,hit⟩
      · subst w
        exact Or.inr ⟨by simpa using pos,hit⟩
      · have ne : w≠a := fun eq => present (eq ▸ inB)
        exact Or.inl ⟨w,inB,by simpa [ne] using pos,hit⟩
    · rintro (⟨w,inB,pos,hit⟩ | ⟨pos,hit⟩)
      · have ne : w≠a := fun eq => present (eq ▸ inB)
        exact ⟨w,Or.inr inB,by simpa [ne] using pos,hit⟩
      · exact ⟨a,Or.inl rfl,by simpa using pos,hit⟩

theorem active_drop (w : ℕ) (present : w∈B.keys) (x : Fin n → Bool) (D : ℕ → Prop) :
    B.active x D ↔ (B.drop w).active x D ∨ (B.value w x=true ∧ D w) := by
  classical
  simp only [active,drop,mem_erase]
  constructor
  · rintro ⟨v,hv,pos,hit⟩
    by_cases eq : v=w
    · exact Or.inr (eq ▸ And.intro pos hit)
    · exact Or.inl ⟨v,⟨eq,hv⟩,pos,hit⟩
  · rintro (⟨v,⟨_,hv⟩,pos,hit⟩ | ⟨pos,hit⟩)
    · exact ⟨v,hv,pos,hit⟩
    · exact ⟨w,present,pos,hit⟩

theorem lift {G H : List Gate} (keep : Lift n G H) (rep : B.represents G) : B.represents H :=
  fun w hw => good_lift n G H (B.value w) keep (rep w hw)

theorem push_cost (G : List Gate) (wf : WFX n G) (rep : B.represents G)
    (a : ℕ) (h : Fn n) (hh : Good n G h) :
    ∃ H, WFX n H ∧ cost 0 H+(B.push a h).keys.card ≤ cost 0 G+B.keys.card+1 ∧
      Lift n G H ∧ (B.push a h).represents H := by
  classical
  by_cases present : a∈B.keys
  · obtain ⟨H,hH,price,keep,new⟩ := combine_or 0 n G wf (B.value a) h (rep a present) hh
    refine ⟨H,hH,by change cost 0 H+(insert a B.keys).card≤_; rw [insert_eq_of_mem present]; omega,keep,?_⟩
    intro w hw
    by_cases eq : w=a
    · subst w
      simpa [push,present] using new
    · have old : w∈B.keys := (mem_insert.mp hw).resolve_left eq
      simpa [push,eq] using good_lift n G H _ keep (rep w old)
  · refine ⟨G,wf,by change cost 0 G+(insert a B.keys).card≤_; rw [card_insert_of_notMem present]; omega,fun _ g => g,?_⟩
    intro w hw
    by_cases eq : w=a
    · subst w
      simpa [push,present] using hh
    · have old : w∈B.keys := (mem_insert.mp hw).resolve_left eq
      simpa [push,eq] using rep w old

end Bag

/-- Replace one wire by both differentiated input positions. -/
def expand (B : Bag n) (j : ℕ) : Bag n :=
  let w := P.inputs+j
  let first := (B.drop w).push (P.a j) (fun x => B.value w x && P.c j x)
  first.push (P.b j) (fun x => B.value w x && P.e j x)

theorem expand_active (B : Bag n) (j : ℕ) (x : Fin n → Bool) (D : ℕ → Prop) :
    (P.expand B j).active x D ↔ (B.drop (P.inputs+j)).active x D ∨
      (B.value (P.inputs+j) x=true ∧ P.summands x D j) := by
  unfold expand
  rw [Bag.active_push,Bag.active_push]
  simp only [Bool.and_eq_true_iff,summands]
  tauto

theorem expand_cost (B : Bag n) (j : ℕ) (on : P.inputs+j∈B.keys) (G : List Gate)
    (wf : WFX n G) (rep : B.represents G) (left : Good n G (P.c j)) (right : Good n G (P.e j)) :
    ∃ H, WFX n H ∧ cost 0 H+(P.expand B j).keys.card ≤ cost 0 G+B.keys.card+1 ∧
      Lift n G H ∧ (P.expand B j).represents H := by
  let w := P.inputs+j
  let D := B.drop w
  let f : Fn n := fun x => B.value w x && P.c j x
  let g : Fn n := fun x => B.value w x && P.e j x
  have drep : D.represents G := fun v hv => rep v (mem_of_mem_erase hv)
  obtain ⟨H1,h1,c1,k1,af⟩ := mult_free G wf _ _ (rep w on) left
  obtain ⟨H2,h2,c2,k2,bg⟩ := mult_free H1 h1 _ _ (good_lift n _ _ _ k1 (rep w on)) (good_lift n _ _ _ k1 right)
  obtain ⟨H3,h3,c3,k3,first⟩ := D.push_cost H2 h2 (D.lift k2 (D.lift k1 drep)) (P.a j) f (good_lift n _ _ _ k2 af)
  obtain ⟨H4,h4,c4,k4,last⟩ := (D.push (P.a j) f).push_cost H3 h3 first (P.b j) g (good_lift n _ _ _ k3 bg)
  have count : D.keys.card+1=B.keys.card := card_erase_add_one on
  exact ⟨H4,h4,by change cost 0 H4+((D.push (P.a j) f).push (P.b j) g).keys.card≤_; omega,
    fun h a => k4 h (k3 h (k2 h (k1 h a))),last⟩

end Flow
end ReverseLinearFlow
