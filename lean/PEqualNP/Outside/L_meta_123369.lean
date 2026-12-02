import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_123369 :
∀ f : Bool × Bool → Bool,
  let edge := fun (x i j : Nat) => x.testBit (j * (j - 1) / 2 + i)
  let triangle := fun x => (List.range 5).any fun k =>
    (List.range k).any fun j =>
      (List.range j).any fun i => edge x i j && edge x i k && edge x j k
  let weight := fun (x : Nat) => ((List.range 10).filter fun i => x.testBit i).length
  let slice := fun x r => decide (r < weight x) || (decide (r = weight x) && triangle x)
  ¬ (∀ x : Fin 1024, 4 ≤ weight x.val → weight x.val ≤ 5 →
    f (slice x.val 4, slice x.val 5) = triangle x.val) := by
  intro f
  dsimp only
  intro h
  have yes : f (true, false) = true := h 519 (by decide) (by decide)
  have no : f (true, false) = false := h 94 (by decide) (by decide)
  exact Bool.noConfusion (yes.symm.trans no)
