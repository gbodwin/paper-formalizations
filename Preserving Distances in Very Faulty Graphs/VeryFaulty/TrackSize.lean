import VeryFaulty.Parabola
set_option exponentiation.threshold 2500
namespace VeryFaulty.Unit.Tracks
open Parabola
abbrev S₀ (h : ℕ) := Start 12 (h^16)
abbrev P₀ (h : ℕ) := Place 12 (h^16) h
abbrev A₀ (h : ℕ) := Dir 12 (h^16)
abbrev C₀ (h : ℕ) := Fin (h^128)
abbrev R₀ (h : ℕ) := RouteId (S₀ h) (A₀ h) (C₀ h)
abbrev V₀ (h : ℕ) := V (S₀ h) (P₀ h) (A₀ h) (C₀ h) h
abbrev I₀ (h : ℕ) := S₀ h × S₀ h
abbrev J₀ (h : ℕ) := C₀ h × P₀ h × P₀ h

variable {h : ℕ}
theorem positions (hh : 100000 ≤ h) :
    Fintype.card (S₀ h) ≤ h^225 ∧ Fintype.card (P₀ h) ≤ h^238 ∧
    Fintype.card (A₀ h) = h^192 ∧ Fintype.card (C₀ h) = h^128 := by
  simp only [S₀,P₀,A₀,C₀,Start,Place,Dir,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  refine ⟨?_,?_,by ring,trivial⟩
  · calc
      _ = 12*h^224 := by ring
      _ ≤ h*h^224 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · calc
      _ ≤ (2*h*h^16)^12*(2*h*(12*(h^16)^2)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
          (Nat.mul_le_mul_right _ (by omega))
      _ = 98304*h^237 := by ring
      _ ≤ h*h^237 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem bits (h : ℕ) : Fintype.card (R₀ h) = 144*h^960 := by
  simp only [R₀,RouteId,C₀,S₀,A₀,Start,Dir,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  ring

theorem terminal_bounds (hh : 100000 ≤ h) :
    Fintype.card (I₀ h) ≤ h^450 ∧ Fintype.card (J₀ h) ≤ (h^302)^2 := by
  obtain ⟨hs,hp,_,hc⟩ := positions hh
  unfold I₀ J₀
  rw [Fintype.card_prod,Fintype.card_prod (α := C₀ h),Fintype.card_prod (α := P₀ h) (β := P₀ h),hc]
  constructor
  · apply (Nat.mul_le_mul hs hs).trans; exact le_of_eq (by ring)
  · apply (Nat.mul_le_mul_left (h^128) (Nat.mul_le_mul hp hp)).trans; exact le_of_eq (by ring)

theorem size_generic (S P A C : Type) [Fintype S] [Fintype P] [Fintype A] [Fintype C]
    (s p a c : ℕ) (hs : Fintype.card S ≤ s) (hp : Fintype.card P ≤ p)
    (ha : Fintype.card A ≤ a) (hc : Fintype.card C ≤ c) :
    Fintype.card (V S P A C h) ≤
      c*((h+1)*(p*p)) + (c*(h*(p*(p*a))) + c*(h*(p*(p*a)))) +
        (2*(c*(h*(s*(p*a)))))*h := by
  simp only [V,Corridor.Node,Site,Lane,Pad,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  have x := Nat.mul_le_mul hc (Nat.mul_le_mul_left h
    (Nat.mul_le_mul hp (Nat.mul_le_mul hp ha)))
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)))
      (Nat.add_le_add x x))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs (Nat.mul_le_mul hp ha))))))

theorem core (hh : 100000 ≤ h) : Fintype.card (V₀ h) ≤ h^800 := by
  obtain ⟨hs,hp,ha,hc⟩ := positions hh
  apply (size_generic _ _ _ _ _ _ _ _ hs hp ha.le hc.le).trans
  have po (i : ℕ) (hi : i ≤ 799) : h^i ≤ h^799 := Nat.pow_le_pow_right (by omega) hi
  calc
    _ = h^605+h^604+2*h^797+2*h^785 := by ring
    _ ≤ 6*h^799 := by
      have := po 605 (by decide); have := po 604 (by decide)
      have := po 797 (by decide); have := po 785 (by decide)
      omega
    _ ≤ h*h^799 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem total (hh : 100000 ≤ h) :
    Fintype.card (V₀ h) + overhead (h^450) 1 h + overhead (h^302) 2 h ≤ h^910 := by
  have hd : 0 < h := by omega
  have l := overhead_one (Nat.pow_pos hd (n := 450)) h
  have r := overhead_two (Nat.pow_pos hd (n := 302)) h
  apply (Nat.add_le_add (Nat.add_le_add (core hh) l) r).trans
  have po (i : ℕ) (hi : i ≤ 909) : h^i ≤ h^909 := Nat.pow_le_pow_right hd hi
  calc
    _ = h^800+9*h^901+27*h^900+25*h^907+75*h^906 := by ring
    _ ≤ 137*h^909 := by
      have := po 800 (by decide); have := po 901 (by decide)
      have := po 900 (by decide); have := po 907 (by decide)
      have := po 906 (by decide)
      omega
    _ ≤ h*h^909 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end VeryFaulty.Unit.Tracks
