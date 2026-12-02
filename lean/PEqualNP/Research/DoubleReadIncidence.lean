import PEqualNP.Research.SingleReadIncidence

/-! # Most incidences must reread both endpoints in a small circuit

The two directions can use different accepting proof trees. A residual edge has
no line-single proof and no point-single proof. The bound applies to arbitrary
binary monotone circuits, with constants displayed for C4-free relations.
-/

namespace ReverseLinearFlow.Layout
open PEqualNP CircuitLowerBounds MetaComplexity TopForm ReadK
open Finset PartialNeighborhoods WeightedCircuit
open scoped Classical
variable {m n t : ℕ} (A : Layout m n t) (I : Fin n → Fin t → Prop) (C : Circuit)

def dual := A.trans (Equiv.sumComm _ _)

theorem dualAssign (x : Fin n → Bool) (y : Fin t → Bool) : assign (dual A) y x=assign A x y := by
  funext i; cases h : A i <;> simp [assign,dual,Equiv.sumComm,h]

abbrev flipRel (l : Fin t) (p : Fin n) := I p l

theorem dualComputes (computes : Computes A I C) : Computes (dual A) (flipRel I) C := by
  intro x y
  change (C.wires (List.ofFn (assign (dual A) x y))).getD C.output false=true ↔ _
  rw [dualAssign]
  exact (computes y x).trans (by
    constructor
    · rintro ⟨p,l,e,pv,lv⟩; exact ⟨l,p,e,lv,pv⟩
    · rintro ⟨l,p,e,lv,pv⟩; exact ⟨p,l,e,pv,lv⟩)

theorem dualTag (i : ℕ) (hi : i < m) : tag (dual A) i=!(tag A i) := by
  simp only [tag,PEqualNP.Outside.L_meta_1943.Base.difp hi]
  cases h : A ⟨i,hi⟩ <;> simp [dual,Equiv.sumComm,h]

theorem mask_congr (C : Circuit) (f g : ℕ → Bool) (xs : List Bool) (same : ∀ i<xs.length, f i=g i) :
    linearParts C f xs=linearParts C g xs := by
  unfold linearParts
  congr 1
  apply List.map_congr_left
  intro z hz
  have lt := List.snd_lt_add_of_mem_zipIdx hz
  change (if f z.2 then (false,z.1) else (z.1,false))=(if g z.2 then (false,z.1) else (z.1,false))
  rw [same z.2 (by simpa using lt)]

theorem single_congr (C : Circuit) (f g : ℕ → Bool) (a b : ℕ) (same : ∀ i < m, f i=g i) :
    lineSingle C m f a b=lineSingle C m g a b := by
  unfold lineSingle
  rw [mask_congr C f g _ (fun i hi => same i (by simpa using hi))]

theorem point_single (p : Fin n) (l : Fin t) :
    lineSingle C m (tag (dual A)) (pointWire (dual A) l) (lineWire (dual A) p)=
      lineSingle C m (fun i => !(tag A i)) (pointWire A p) (lineWire A l) := by
  have a : pointWire (dual A) l=lineWire A l := rfl
  have b : lineWire (dual A) p=pointWire A p := rfl
  unfold lineSingle
  rw [a,b]
  have commute : (fun i : ℕ => i == lineWire A l || i == pointWire A p)=
      (fun i => i == pointWire A p || i == lineWire A l) := by funext i; exact Bool.or_comm _ _
  rw [commute]
  rw [mask_congr C (tag (dual A)) (fun i => !(tag A i)) _ (fun i hi => dualTag A i (by simpa using hi))]

noncomputable def fiber (Z : Fin t → Finset (Fin n)) : Finset (Fin n × Fin t) :=
  univ.biUnion (fun l => (Z l).image (fun p => (p,l)))

@[simp] theorem mem_fiber (Z : Fin t → Finset (Fin n)) (p : Fin n) (l : Fin t) :
    (p,l)∈fiber Z ↔ p∈Z l := by simp [fiber,Prod.ext_iff]

theorem fiber_card (Z : Fin t → Finset (Fin n)) : (fiber Z).card=∑ l, (Z l).card := by
  unfold fiber
  rw [card_biUnion]
  · apply sum_congr rfl
    intro l _
    exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro w hi hj
    obtain ⟨_,_,a⟩ := mem_image.mp hi
    obtain ⟨_,_,b⟩ := mem_image.mp hj
    exact ne (congrArg Prod.snd (a.trans b.symm))

noncomputable def residual := (fiber (hood I)).filter (fun e =>
  lineSingle C m (tag A) (pointWire A e.1) (lineWire A e.2)=false ∧
  lineSingle C m (fun i => !(tag A i)) (pointWire A e.1) (lineWire A e.2)=false)

private def transpose : (Fin t × Fin n) ↪ (Fin n × Fin t) := ⟨Prod.swap,Prod.swap_injective⟩

theorem covered : (fiber (hood I)).card ≤ (∑ l, (singleCol A I C l).card)+
    (∑ p, (singleCol (dual A) (flipRel I) C p).card)+(residual A I C).card := by
  let X := fiber (singleCol A I C)
  let Y := (fiber (singleCol (dual A) (flipRel I) C)).map transpose
  have inc : fiber (hood I) ⊆ (X∪Y)∪residual A I C := by
    rintro ⟨p,l⟩ h
    have edge := (mem_fiber _ p l).mp h
    cases a : lineSingle C m (tag A) (pointWire A p) (lineWire A l) with
    | true => exact mem_union_left _ (mem_union_left _ ((mem_fiber _ _ _).mpr (mem_filter.mpr ⟨edge,a⟩)))
    | false =>
      cases b : lineSingle C m (fun i => !(tag A i)) (pointWire A p) (lineWire A l) with
      | true =>
        apply mem_union_left _ (mem_union_right _ _)
        have dualedge : l∈hood (flipRel I) p := (mem_hood (flipRel I)).mpr ((mem_hood I).mp edge)
        exact mem_map.mpr ⟨(l,p),(mem_fiber _ _ _).mpr (mem_filter.mpr ⟨dualedge,(point_single A C p l).trans b⟩),rfl⟩
      | false => exact mem_union_right _ (mem_filter.mpr ⟨h,a,b⟩)
  have hi := (card_le_card inc).trans (card_union_le _ _)
  have lo := card_union_le X Y
  have xcard := fiber_card (singleCol A I C)
  have ycard : Y.card=∑ p, (singleCol (dual A) (flipRel I) C p).card := by dsimp only [Y]; rw [card_map,fiber_card]
  change X.card=_ at xcard
  omega

theorem dualFour (four : ∀ l k, l≠k → (hood I l∩hood I k).card≤1) :
    ∀ p q, p≠q → (hood (flipRel I) p∩hood (flipRel I) q).card≤1 := by
  intro p q ne
  apply card_le_one.mpr
  intro l hl k hk
  by_contra lk
  simp only [mem_inter,mem_hood,flipRel] at hl hk
  exact ne (card_le_one.mp (four l k lk) p (by simp [hl.1,hk.1]) q (by simp [hl.2,hk.2]))

theorem both_counts (ao : IsAO2 m C) (computes : Computes A I C) (nonempty : ∃ p l, I p l)
    (four : ∀ l k, l≠k → (hood I l∩hood I k).card≤1) :
    (fiber (hood I)).card+(contributing I).card+(contributing (flipRel I)).card ≤
      2*C.size+Program.forwardCost (BM A C ao) C.size+Program.forwardCost (BM (dual A) C ao) C.size+2+
        (residual A I C).card := by
  obtain ⟨p,l,e⟩ := nonempty
  have left := single_count A I C ao computes ⟨p,l,e⟩ four
  have right := single_count (dual A) (flipRel I) C ao (dualComputes A I C computes) ⟨l,p,e⟩ (dualFour I four)
  have cov := covered A I C
  omega

theorem double_count (ao : IsAO2 m C) (computes : Computes A I C) (nonempty : ∃ p l, I p l)
    (four : ∀ l k, l≠k → (hood I l∩hood I k).card≤1) :
    (fiber (hood I)).card+(contributing I).card+(contributing (flipRel I)).card ≤
      2*(C.size+cost 0 C.gates)+2+(residual A I C).card := by
  obtain ⟨p,l,e⟩ := nonempty
  have left := single_or_count A I C ao computes ⟨p,l,e⟩ four
  have right := single_or_count (dual A) (flipRel I) C ao (dualComputes A I C computes) ⟨l,p,e⟩ (dualFour I four)
  have cov := covered A I C
  omega

end ReverseLinearFlow.Layout
