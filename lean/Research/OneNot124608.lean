import PEqualNP.Defs.NotBracket
import PEqualNP.Outside.V_meta_125243__k12

namespace OpenGoat.OneNot124608

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table (i j : Fin 6) : Bool := Nat.testBit 295767997 (6 * i.val + j.val)

-- Inputs 0 through 5 select a row; inputs 6 through 11 select a column.
-- Wires 12 and 15 mark two sets of inputs. Their intersection (wire 18)
-- is accepted. On row 0, their union with column 2 supplies the other
-- accepted cells except column 4, which is already accepted by wire 22.
def witness : Circuit := ⟨[
  ⟨.or,  [6, 3]⟩,    -- 12
  ⟨.or,  [9, 4]⟩,    -- 13
  ⟨.or,  [12, 5]⟩,   -- 14
  ⟨.or,  [13, 11]⟩,  -- 15
  ⟨.or,  [10, 1]⟩,   -- 16
  ⟨.not, [14]⟩,      -- 17
  ⟨.and, [15, 12]⟩,  -- 18
  ⟨.or,  [12, 15]⟩,  -- 19
  ⟨.or,  [19, 8]⟩,   -- 20
  ⟨.or,  [0, 18]⟩,   -- 21
  ⟨.and, [16, 17]⟩,  -- 22
  ⟨.and, [20, 21]⟩,  -- 23
  ⟨.or,  [22, 23]⟩   -- 24
], 24⟩

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧
    PEqualNP.Represents.Represents table C := by
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

-- The unrestricted lower bound also applies to every one-NOT circuit.
theorem lower (C : Circuit) (hf : FanInTwo C) (hb : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents table C) : 12 ≤ C.size :=
  PEqualNP.Outside.V_meta_125243__k12.2 C hf hb hr

end OpenGoat.OneNot124608
