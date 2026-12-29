import PartialEFT.Ovoid

namespace PartialEFT.Suzuki
open Finset

abbrev Direction (K : Type) := Option (K × K)
abbrev ConePoint (K : Type) := Option (Direction K × K)
abbrev Flag (K : Type) := Direction K × Option K

variable {K : Type} [Field K]
namespace Twist
variable (T : Twist K)

/-- Normal form for the 5 coordinates. First coordinate runs along the vertex. -/
def vec : ConePoint K → K × (K × K × K × K)
  | none => (1,0)
  | some (d,x) => (x,T.ray d)

theorem vec_ne (p : ConePoint K) : T.vec p ≠ 0 := by
  rcases p with _|⟨d,x⟩
  · simp [vec,Prod.ext_iff]
  · exact fun h => T.ray_ne d (congrArg Prod.snd h)

theorem unique_vec {p q : ConePoint K} {t : K}
    (eq : T.vec p = t • T.vec q) : p=q ∧ t=1 := by
  have z : t ≠ 0 := by rintro rfl; rw [zero_smul] at eq; exact T.vec_ne _ eq
  rcases p with _|⟨a,x⟩ <;> rcases q with _|⟨b,y⟩ <;>
    simp only [vec,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq,mul_one,smul_zero] at eq
  · exact ⟨rfl,eq.1.symm⟩
  · exact False.elim (smul_ne_zero z (T.ray_ne b) eq.2.symm)
  · exact False.elim (T.ray_ne a eq.2)
  · obtain ⟨rfl,rfl⟩ := T.unique_ray eq.2
    exact ⟨by rw [eq.1,one_mul],rfl⟩

/-- Projective membership in the line spanned by the apex and a direction. -/
def On (d : Direction K) (p : ConePoint K) :=
  ∃ a b : K, T.vec p = (a,b • T.ray d)

theorem on_apex (d : Direction K) : T.On d none := ⟨1,0,by simp [vec]⟩

theorem on_finite (d e : Direction K) (x : K) :
    T.On d (some (e,x)) ↔ e=d := by
  constructor
  · rintro ⟨a,b,h⟩
    exact (T.unique_ray (congrArg Prod.snd h)).1
  · rintro rfl
    exact ⟨x,1,by simp [vec]⟩

/-- Every nonzero pair of coefficients of this span gives one of our representatives. -/
theorem complete_line (d : Direction K) (a b : K) (ne : a ≠ 0 ∨ b ≠ 0) :
    ∃ p, T.On d p ∧ ∃ t : K, t ≠ 0 ∧ (a,b • T.ray d) = t • T.vec p := by
  by_cases z : b=0
  · subst b
    exact ⟨none,T.on_apex d,a,ne.resolve_right (not_not.mpr rfl),by simp [vec]⟩
  · exact ⟨some (d,a/b),(T.on_finite _ _ _).mpr rfl,b,z,by simp [vec,mul_div_cancel₀ _ z]⟩

end Twist

/-- Use the paper's dual orientation. Each local line is a left vertex.
The central right vertex is the apex. -/
def leaf (d : Direction K) : Option K → ConePoint K := Option.map (fun t => (d,t))

omit [Field K] in
theorem leaf_inj (d : Direction K) : Function.Injective (leaf d) := by
  rintro (_|x) (_|y) <;> simp [leaf]

def cone (K : Type) : Incidence (Direction K) (ConePoint K) (Flag K) where
  point := Prod.fst
  line f := leaf f.1 f.2
  unique := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eq h
    change a=b at eq
    subst b
    exact Prod.ext rfl (leaf_inj a h)

theorem Twist.line_iff (T : Twist K) (d : Direction K) (p : ConePoint K) :
    T.On d p ↔ ∃ t : Option K, leaf d t = p := by
  rcases p with _|⟨e,x⟩
  · exact iff_of_true (T.on_apex d) ⟨none,rfl⟩
  rw [T.on_finite]
  constructor
  · rintro rfl
    exact ⟨some x,rfl⟩
  · rintro ⟨_|y,h⟩
    · contradiction
    · exact (congrArg Prod.fst (Option.some.inj h)).symm

theorem Twist.incident (T : Twist K) (d : Direction K) (p : ConePoint K) :
    T.On d p ↔ ∃ e, (cone K).point e = d ∧ (cone K).line e = p := by
  rw [T.line_iff]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨(d,x),rfl,h⟩
  · rintro ⟨⟨e,x⟩,rfl,h⟩
    exact ⟨x,h⟩

variable [Fintype K]

omit [Field K] in
theorem direction_count (K : Type) [Fintype K] :
    Fintype.card (Direction K) = (Fintype.card K)^2+1 := by
  simp [Direction,sq]

omit [Field K] in
theorem cone_count (K : Type) [Fintype K] :
    Fintype.card (ConePoint K) = ((Fintype.card K)^2+1)*Fintype.card K+1 := by
  simp [ConePoint,Direction,sq]

end PartialEFT.Suzuki
