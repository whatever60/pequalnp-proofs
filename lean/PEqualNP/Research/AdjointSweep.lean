import PEqualNP.Research.ReverseLinearFlow

/-! # Adjoint outputs of a binary linear flow -/

namespace ReverseLinearFlow.Flow
open PEqualNP CircuitLowerBounds PEqualNP.Outside.L_meta_1943.Base
open Finset WeightedCircuit
open scoped Classical
variable {n : ℕ} (P : Flow n)

/-- A downward implication suffices for completeness and an upward implication for
soundness. The last clause tracks ordinary, unweighted reachability. -/
structure Propagates (B T : Bag n) : Prop where
  down : ∀ (x : Fin n → Bool) (D : ℕ → Prop),
    (∀ j<P.gates, D (P.inputs+j) → P.summands x D j) → B.active x D → T.active x D
  up : ∀ (x : Fin n → Bool) (D : ℕ → Prop),
    (∀ j<P.gates, P.summands x D j → D (P.inputs+j)) → T.active x D → B.active x D
  wired : ∀ D : ℕ → Prop, (∀ j<P.gates, D (P.inputs+j) → D (P.a j) ∨ D (P.b j)) →
    (∃ w∈B.keys, D w) → ∃ w∈T.keys, D w

theorem propagates_refl (B : Bag n) : P.Propagates B B :=
  ⟨fun _ _ _ h => h,fun _ _ _ h => h,fun _ _ h => h⟩

theorem Propagates.trans {B H T : Bag n} (one : P.Propagates B H) (two : P.Propagates H T) : P.Propagates B T :=
  ⟨fun x D f h => two.down x D f (one.down x D f h), fun x D f h => one.up x D f (two.up x D f h),
   fun D f h => two.wired D f (one.wired D f h)⟩

theorem expand_propagates (B : Bag n) (j : ℕ) (hj : j<P.gates) (on : P.inputs+j∈B.keys) :
    P.Propagates B (P.expand B j) := by
  classical
  constructor
  · intro x D down h
    rw [P.expand_active]
    rcases (B.active_drop _ on x D).mp h with old | ⟨weight,hit⟩
    · exact Or.inl old
    · exact Or.inr ⟨weight,down j hj hit⟩
  · intro x D up h
    rw [B.active_drop _ on]
    rcases (P.expand_active B j x D).mp h with old | ⟨weight,hit⟩
    · exact Or.inl old
    · exact Or.inr ⟨weight,up j hj hit⟩
  · rintro D down ⟨v,hv,hit⟩
    change ∃ w∈insert (P.b j) (insert (P.a j) (B.keys.erase (P.inputs+j))), D w
    by_cases eq : v=P.inputs+j
    · rw [eq] at hit
      rcases down j hj hit with a | b
      · exact ⟨_,by simp,a⟩
      · exact ⟨_,by simp,b⟩
    · exact ⟨v,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eq,hv⟩)),hit⟩

theorem sweep (k : ℕ) (hk : k≤P.gates) (B : Bag n) (G : List Gate) (wf : WFX n G)
    (bound : ∀ w∈B.keys, w < P.inputs+k) (rep : B.represents G)
    (guards : ∀ j<P.gates, Good n G (P.c j) ∧ Good n G (P.e j)) :
    ∃ H T, WFX n H ∧ T.represents H ∧ (∀ w∈T.keys, w < P.inputs) ∧ P.Propagates B T ∧
      cost 0 H+T.keys.card ≤ cost 0 G+B.keys.card+k := by
  classical
  induction k generalizing B G with
  | zero => exact ⟨G,B,wf,rep,by simpa using bound,P.propagates_refl B,by omega⟩
  | succ k ih =>
    have hj : k<P.gates := by omega
    by_cases active : P.inputs+k∈B.keys
    · obtain ⟨Q,valid,budget,keep,new⟩ := P.expand_cost B k active G wf rep (guards k hj).1 (guards k hj).2
      have smaller : ∀ w∈(P.expand B k).keys, w < P.inputs+k := by
        intro w hw
        rcases mem_insert.mp hw with eq | hw
        · exact eq ▸ (P.earlier k hj).2
        rcases mem_insert.mp hw with eq | hw
        · exact eq ▸ (P.earlier k hj).1
        obtain ⟨ne,old⟩ := mem_erase.mp hw
        have := bound w old
        omega
      obtain ⟨H,T,ok,good,ends,prop,price⟩ := ih (by omega) _ Q valid smaller new
        (fun j h => ⟨good_lift n _ _ _ keep (guards j h).1,good_lift n _ _ _ keep (guards j h).2⟩)
      exact ⟨H,T,ok,good,ends,(P.expand_propagates B k hj active).trans P prop,by omega⟩
    · have smaller : ∀ w∈B.keys, w < P.inputs+k := by
        intro w hw
        have := bound w hw
        have ne : w≠P.inputs+k := fun eq => active (eq ▸ hw)
        omega
      obtain ⟨H,T,ok,good,ends,prop,price⟩ := ih (by omega) B G wf smaller rep guards
      exact ⟨H,T,ok,good,ends,prop,by omega⟩

def seed (w : ℕ) : Bag n := ⟨{w},fun _ _ => true⟩

@[simp] theorem seed_active (w : ℕ) (x : Fin n → Bool) (D : ℕ → Prop) :
    (seed w).active x D ↔ D w := by simp [Bag.active,seed]

theorem adjoints (out : ℕ) (valid : out < P.inputs+P.gates) (G : List Gate) (wf : WFX n G)
    (guards : ∀ j<P.gates, Good n G (P.c j) ∧ Good n G (P.e j)) :
    ∃ H T, WFX n H ∧ T.represents H ∧ (∀ w∈T.keys, w < P.inputs) ∧ P.Propagates (seed out) T ∧
      cost 0 H+T.keys.card ≤ cost 0 G+P.gates+1 := by
  obtain ⟨H,T,h,r,b,p,c⟩ := P.sweep P.gates le_rfl (seed out) G wf
    (fun w hw => (mem_singleton.mp hw) ▸ valid) (fun _ _ => Or.inr (Or.inl rfl)) guards
  have cap : (seed (n:=n) out).keys.card=1 := card_singleton _
  exact ⟨H,T,h,r,b,p,by omega⟩

end ReverseLinearFlow.Flow
