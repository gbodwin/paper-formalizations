import PathDiscrepancy.Scale
/-! Proposition 6.2. An edge records its starting layer, starting integer
height and integer rise. Layer offsets may be arbitrary and are shared by
all vertices of that layer. Count distinct interior crossing points. -/
namespace PathDiscrepancy.Grid
open Finset
abbrev Edge := (ℕ × ℕ) × ℕ
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def point (ψ : ℕ → R) (e : Edge) (t : R) : R × R :=
  (e.1.1 + t, e.1.2 + ψ e.1.1 + t * ((e.2 : R) + (ψ (e.1.1+1) - ψ e.1.1)))

def hit (ψ : ℕ → R) (e f : Edge) (z : R × R) : Prop :=
  e ≠ f ∧ ∃ t u, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ point ψ e t = z ∧ point ψ f u = z

variable {ψ : ℕ → R} {e f : Edge} {z : R × R}

theorem common_strip (h : hit ψ e f z) :
    e.1.1 = f.1.1 ∧ ∃ t, 0 < t ∧ t < 1 ∧ point ψ e t = z ∧
      (e.1.2 : R) + t*e.2 = (f.1.2 : R) + t*f.2 := by
  obtain ⟨_,t,u,pt,lt,pu,lu,he,hf⟩ := h
  have ex : (e.1.1 : R) + t = (f.1.1 : R) + u := congrArg Prod.fst (he.trans hf.symm)
  have le : e.1.1 < f.1.1 + 1 := by
    apply (Nat.cast_lt (α := R)).mp
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have ge : f.1.1 < e.1.1 + 1 := by
    apply (Nat.cast_lt (α := R)).mp
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have layer : e.1.1 = f.1.1 := by omega
  rw [layer] at ex
  have eq := add_left_cancel ex
  subst u
  refine ⟨layer,t,pt,lt,he,?_⟩
  have ey := congrArg Prod.snd (he.trans hf.symm)
  simp only [point,layer] at ey
  linarith

theorem one_crossing {z' : R × R} (h : hit ψ e f z) (h' : hit ψ e f z') : z = z' := by
  obtain ⟨i,t,_,_,et,eq⟩ := common_strip h
  obtain ⟨_,u,_,_,eu,eq'⟩ := common_strip h'
  have ne : (e.2 : R) ≠ f.2 := by
    intro same
    rw [same] at eq
    have j : e.1.2 = f.1.2 := Nat.cast_injective (add_right_cancel eq)
    exact h.1 (Prod.ext (Prod.ext i j) (Nat.cast_injective same))
  have diff : t*((e.2:R)-f.2) = u*((e.2:R)-f.2) := by linarith
  have same := mul_right_cancel₀ (sub_ne_zero.mpr ne) diff
  rw [← et,← eu,same]

theorem nearby {D : ℕ} (h : hit ψ e f z) (he : e.2 ≤ D) (hf : f.2 ≤ D) :
    e.1.2 ≤ f.1.2 + D ∧ f.1.2 ≤ e.1.2 + D := by
  obtain ⟨_,t,ht,lt,_,eq⟩ := common_strip h
  have bounds (m : ℕ) (hm : m ≤ D) : 0 ≤ t*m ∧ t*m ≤ (D:R) := by
    refine ⟨mul_nonneg ht.le (Nat.cast_nonneg _),?_⟩
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) lt.le).trans (Nat.cast_le.mpr hm)
  obtain ⟨a,b⟩ := bounds _ he
  obtain ⟨c,d⟩ := bounds _ hf
  constructor <;> apply (Nat.cast_le (α := R)).mp <;> rw [Nat.cast_add] <;> linarith

/-- The explicit count is n(D+1)²(2D+1) for rises at most D. Even a
concurrence of many edges creates only one point in X. -/
theorem crossing_count (ψ : ℕ → R) (S : Finset (ℕ × ℕ)) (D : ℕ)
    (E : Finset Edge) (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D)
    (X : Finset (R × R)) (cross : ∀ z ∈ X, ∃ e ∈ E, ∃ f ∈ E, hit ψ e f z) :
    X.card ≤ S.card * (D+1) * ((2*D+1)*(D+1)) := by
  classical
  choose! a ha b hb hits using cross
  have cap : E.card ≤ S.card * (D+1) := by
    have sub : E ⊆ S ×ˢ range (D+1) := by
      intro p hp
      exact mem_product.mpr ⟨(valid p hp).1,mem_range.mpr (Nat.lt_succ_of_le (valid p hp).2)⟩
    simpa using card_le_card sub
  let code := fun z => (a z, ((b z).1.2 + D - (a z).1.2,(b z).2))
  let T := E ×ˢ (range (2*D+1) ×ˢ range (D+1))
  have inj : X.card ≤ T.card := by
    apply card_le_card_of_injOn code
    · intro z hz
      have h := nearby (hits z hz) (valid _ (ha z hz)).2 (valid _ (hb z hz)).2
      exact mem_product.mpr ⟨ha z hz,mem_product.mpr ⟨mem_range.mpr (by dsimp [code]; omega),
        mem_range.mpr (Nat.lt_succ_of_le (valid _ (hb z hz)).2)⟩⟩
    intro z hz z' hz' same
    have eq : a z = a z' := congrArg Prod.fst same
    have diff : (b z).1.2 + D - (a z).1.2 = (b z').1.2 + D - (a z').1.2 :=
      congrArg (fun c => c.2.1) same
    have last : (b z).2 = (b z').2 := congrArg (fun c => c.2.2) same
    have h := nearby (hits z hz) (valid _ (ha z hz)).2 (valid _ (hb z hz)).2
    have h' := nearby (hits z' hz') (valid _ (ha z' hz')).2 (valid _ (hb z' hz')).2
    have layer := (common_strip (hits z hz)).1
    have layer' := (common_strip (hits z' hz')).1
    rw [eq] at diff h layer
    have eq' : b z = b z' := Prod.ext (Prod.ext (layer.symm.trans layer') (by omega)) last
    have hz0 := hits z hz
    rw [eq,eq'] at hz0
    exact one_crossing hz0 (hits z' hz')
  apply inj.trans
  ·
    simp only [T,card_product,card_range]
    exact Nat.mul_le_mul_right _ cap

end PathDiscrepancy.Grid
