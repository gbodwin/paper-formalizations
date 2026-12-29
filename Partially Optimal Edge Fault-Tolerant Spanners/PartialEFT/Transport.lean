import PartialEFT.Bands
namespace PartialEFT.Suzuki.Wilson
open scoped Pointwise
variable {K G : Type} [Field K] [Group G] [MulAction G (Space K)]

def low (i d : ℕ) (z : Space K) := ∀ j, z j ≠ 0 → wt i j ≤ d

def Tracks (K : Type) [Field K] {G : Type} [Group G] [MulAction G (Space K)]
    (g : G) (i k : ℕ) := ∀ d (z : Space K), low i d (g • z) ↔ low k d z

variable {i j k : ℕ} {g u : G}

theorem Tracks.mul (a : Tracks K g i j) (b : Tracks K u j k) : Tracks K (g*u) i k := by
  intro d z
  rw [mul_smul,a d,b d]

theorem Tracks.inv (a : Tracks K g i j) : Tracks K g⁻¹ j i := by
  intro d z
  rw [← a d,smul_inv_smul]


def parabolic (K : Type) [Field K] (G : Type) [Group G] [MulAction G (Space K)] : Subgroup G where
  carrier := {g | Tracks K g 0 0}
  one_mem' := by change Tracks K (1:G) 0 0; intro d z; rw [one_smul]
  mul_mem' := fun a b => Tracks.mul a b
  inv_mem' := fun a => Tracks.inv a

/-- Matrix support implication, allowing cancellation and zero entries. -/
def Sparse (K : Type) [Field K] {G : Type} [Group G] [MulAction G (Space K)]
    (g : G) (r : Index → Index → Prop) :=
  ∀ (z : Space K) (y : Index), (g • z) y ≠ 0 → ∃ x, z x ≠ 0 ∧ r x y

def reflEntry (b : Bool) (x y : Index) :=
  y = mirror b x ∨ (x = 5 ∨ x = 14) ∧ (y = 5 ∨ y = 14)

def rootEntry (b : Bool) (x y : Index) := y=x ∨ (x,y) ∈ entries b

theorem mapped {r : Index → Index → Prop} (h : Sparse K g r)
    (inc : ∀ x y, r x y → wt i y ≤ wt j x) {z : Space K} {d : ℕ} (hz : low j d z) :
    low i d (g • z) := by
  intro y hy
  obtain ⟨x,hx,e⟩ := h z y hy
  exact (inc x y e).trans (hz x hx)

theorem reflTrack (hi : i ≤ 8) (sq : g*g=1) (h : Sparse K g (reflEntry (oddSide i))) :
    Tracks K g i (after i) := by
  have e : ∀ x y, reflEntry (oddSide i) x y →
      wt i y = wt (after i) x ∧ wt (after i) y = wt i x := by
    intro x y t
    have a := mirror_table ⟨i,by omega⟩ x
    change wt i (mirror (oddSide i) x) = wt (after i) x ∧
      wt (after i) (mirror (oddSide i) x) = wt i x at a
    rcases t with rfl|⟨u,v⟩
    · exact a
    have c : wt i 5 = wt i 14 := zero_block ⟨i,by omega⟩
    have d : wt (after i) 5 = wt (after i) 14 :=
      zero_block ⟨after i,by unfold after; split <;> omega⟩
    have m : ∀ b, mirror b 5 = 5 ∧ mirror b 14 = 14 := by decide
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
      simp only [(m _).1,(m _).2,c,d] at a ⊢ <;> exact a
  intro d z
  constructor
  · intro a
    have b := mapped h (fun x y t => (e x y t).2.le) a
    rwa [← mul_smul,sq,one_smul] at b
  · exact mapped h fun x y t => (e x y t).1.le

/-- Allowed products of the indicated root operation and diagonals. -/
inductive Positive (K : Type) [Field K] {G : Type} [Group G] [MulAction G (Space K)]
    (b : Bool) : G → Prop
  | one : Positive K b 1
  | append {g u : G} : Positive K b g → Sparse K u (rootEntry b) → Positive K b (g*u)

theorem positiveTrack [Finite K] (hi : i ≤ 8) (h : Positive K (oddSide i) g) :
    Tracks K g i i := by
  induction h with
  | one => intro d z; rw [one_smul]
  | @append a u _ h ih =>
    apply ih.mul
    intro d z
    have f : ∀ z : Space K, low i d z → low i d (u • z) := by
      intro v
      apply mapped h
      rintro x y (rfl|e)
      · exact le_rfl
      · exact root_table ⟨i,by omega⟩ (x,y) e
    refine ⟨fun z' => ?_,f z⟩
    let L := {x : Space K // low i d x}
    let F : L → L := fun x => ⟨u • x.val,f _ x.property⟩
    have inj : Function.Injective F := fun _ _ r =>
      Subtype.ext (MulAction.injective u (congrArg Subtype.val r))
    obtain ⟨v,e⟩ := Finite.surjective_of_injective inj ⟨u • z,z'⟩
    have a : v.val = z := MulAction.injective u (congrArg Subtype.val e)
    exact a ▸ v.property

end PartialEFT.Suzuki.Wilson
