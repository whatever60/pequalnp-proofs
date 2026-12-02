module

public import PEqualNP.Research.TuranAnchor
public import PEqualNP.Research.SubcubicSatClique

/-! # The fixed Turán layer realizes occurrence-based 3-SAT at any part size

Variable positions use the first two states of their part and clause
positions use the first three. The common part size can be any q ≥ 3.
-/

public section
namespace TuranAnchorSat
open Finset SimpleGraph
open SubcubicSatClique (Occ part)
open scoped Classical
variable {C : Type*} (q : ℕ)

abbrev States (q : ℕ) := Fin (q+3)
def allowed (z : SubcubicSatClique.Part C × States q) : Prop :=
  match z.1 with
  | .inl _ => z.2.val<2
  | .inr _ => z.2.val<3

def decode (i : SubcubicSatClique.Part C) (z : States q) : SubcubicSatClique.Vertex C :=
  match i with
  | .inl o => .inl (o,decide (z.val=1))
  | .inr c => .inr (c,⟨z.val%3,Nat.mod_lt _ (by decide)⟩)

def code : SubcubicSatClique.Vertex C → States q
  | .inl (_,false) => 0
  | .inl (_,true) => 1
  | .inr (_,i) => ⟨i.val,by omega⟩

theorem part_decode (i : SubcubicSatClique.Part C) (z : States q) : part (decode q i z)=i := by
  cases i <;> rfl

theorem valid_code (u : SubcubicSatClique.Vertex C) : allowed q (part u,code q u) := by
  rcases u with ⟨o,(_|_)⟩|⟨c,i⟩
  · change (0 : ℕ)<2; decide
  · change (1 : ℕ)<2; decide
  · exact i.isLt

theorem decode_code (u : SubcubicSatClique.Vertex C) : decode q (part u) (code q u)=u := by
  rcases u with ⟨o,(_|_)⟩|⟨c,i⟩
  · rfl
  · rfl
  · simp [decode,part,code,Nat.mod_eq_of_lt i.isLt]

variable (T : Equiv.Perm (Occ C)) (want : Occ C → Bool)
def compat (x y : SubcubicSatClique.Part C × States q) := allowed q x → allowed q y →
  ¬(SubcubicSatClique.graph T want).Adj (decode q x.1 x.2) (decode q y.1 y.2)

theorem compat_sym (x y : SubcubicSatClique.Part C × States q) : compat q T want x y → compat q T want y x :=
  fun h hy hx adj => h hx hy adj.symm

variable [Fintype C]
theorem sat_projection (a b : States q) (ne : a≠b) :
    (∃ S : Finset (TuranAnchor.Vertex (SubcubicSatClique.Part C) (States q)), S.card=Fintype.card (SubcubicSatClique.Part C)+2 ∧
      (TuranAnchor.graph a b ne (allowed q) (compat q T want) (compat_sym q T want)).IsClique
        (S : Set (TuranAnchor.Vertex (SubcubicSatClique.Part C) (States q)))) ↔ SubcubicSatClique.Sat T want := by
  classical
  rw [TuranAnchor.saturation,←SubcubicSatClique.saturation_iff]
  constructor
  · rintro ⟨f,ok,hits⟩
    let g (i : SubcubicSatClique.Part C) := decode q i (f i)
    have back (i : SubcubicSatClique.Part C) : part (g i)=i := part_decode q i (f i)
    have inject : Function.Injective g := fun i j eq =>
      (back i).symm.trans ((congrArg part eq).trans (back j))
    refine ⟨univ.image g,by simp [card_image_of_injective _ inject,Fintype.card_sum],?_⟩
    intro u hu v hv adj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have ij : i≠j := fun eq => adj.ne (congrArg g eq)
    exact hits i j ij (ok i) (ok j) adj
  · rintro ⟨A,size,ok⟩
    have all : A.image part=univ := eq_univ_of_card _ (by
      rw [card_image_of_injOn (SubcubicSatClique.part_inj T want ok),size,Fintype.card_sum])
    have partHas (i : SubcubicSatClique.Part C) : ∃ u∈A, part u=i := mem_image.mp (all.symm ▸ mem_univ i)
    choose f mem atPart using partHas
    refine ⟨fun i => code q (f i),fun i => ?_,fun i j _ _ _ => ?_⟩
    · rw [←atPart i]
      simpa [atPart] using valid_code q (f i)
    · have di : decode q i (code q (f i))=f i := by simpa only [atPart] using decode_code q (f i)
      have dj : decode q j (code q (f j))=f j := by simpa only [atPart] using decode_code q (f j)
      simpa only [di,dj] using ok _ (mem i) _ (mem j)

end TuranAnchorSat
