import OnlineReachabilityPreservers.GladeLocal

/-! Pay for a star using one vertex, or two when a leaf is also removed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V] {rank : V → ℕ}
  {F : Finset (V × V)} {x y : V}

theorem Pays.raise {k l : ℕ} (a : Pays F k) (le : k ≤ l) : Pays F l := by
  obtain ⟨D,b,ok⟩ := a
  exact ⟨D,b.trans (Nat.mul_le_mul_right _ le),ok⟩

theorem root (inc : ∀ e ∈ F, rank e.1 < rank e.2)
    (out : ∀ e ∈ F, e.1 = x) (not_one : F.card ≠ 1) : Pays F (3+7*F.card) := by
  by_cases many : 3 ≤ F.card
  · exact (center x (fun e m => .inl (out e m))).raise (by omega)
  by_cases zero : F.card = 0
  · rw [card_eq_zero.mp zero]
    exact empty
  have two : F.card = 2 := by omega
  obtain ⟨⟨a,b⟩,⟨c,d⟩,ne,rfl⟩ := card_eq_two.mp two
  have f := out (a,b) (by simp)
  have g := out (c,d) (by simp)
  change a = x at f
  change c = x at g
  subst a c
  have xb : x ≠ b := fun h => (inc (x,b) (by simp)).ne (congrArg rank h)
  have xd : x ≠ d := fun h => (inc (x,d) (by simp)).ne (congrArg rank h)
  have bd : b ≠ d := by rintro rfl; exact ne rfl
  exact (source xb xd bd).raise (by omega)

theorem leaf (inc : ∀ e ∈ F, rank e.1 < rank e.2)
    (on : ∀ e ∈ F, e.1 = y ∨ e.2 = y) (hit : (x,y) ∈ F) :
    Pays F (6+7*F.card) := by
  have xy : x ≠ y := fun h => (inc (x,y) hit).ne (congrArg rank h)
  by_cases many : 3 ≤ F.card
  · exact (center y on).raise (by omega)
  have size := card_erase_add_one hit
  by_cases zero : (F.erase (x,y)).card = 0
  · have eq : F = {(x,y)} := by
      have e := insert_erase hit
      rw [card_eq_zero.mp zero] at e
      exact e.symm
    rw [eq]
    exact (single xy).raise (by simp)
  obtain ⟨⟨a,b⟩,eq⟩ := card_eq_one.mp (show (F.erase (x,y)).card = 1 by omega)
  have m : (a,b) ∈ F.erase (x,y) := by rw [eq]; simp
  obtain ⟨diff,ab⟩ := mem_erase.mp m
  have ne : a ≠ b := fun h => (inc (a,b) ab).ne (congrArg rank h)
  have rev : a = y → b ≠ x := by
    rintro rfl rfl
    exact lt_asymm (inc _ hit) (inc _ ab)
  have pay := double xy ne diff.symm (on _ ab) rev
  rw [← eq,insert_erase hit] at pay
  exact pay.raise (by omega)

end OnlineReachabilityPreservers.Detour.Glade
