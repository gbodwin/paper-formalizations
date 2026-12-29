import PartialEFT.Extract
namespace PartialEFT.Suzuki.Return
variable {K : Type} [Field K] {T : Twist K} {v y : Space K}

/-- The component off the apex in Wilson's four-coordinate order. -/
def coordinates (y : Space K) := (y 19,y 11,y 10,y 1)

theorem nontrivial_block {a : K} (na : a ≠ 0)
    (h : Supported five y) (hv : v = a • unit K 0)
    (ne : ∀ s : K, y ≠ s • v) : coordinates y ≠ 0 := by
  intro b
  change (y 19,y 11,y 10,y 1) = (0,0,0,0) at b
  simp only [Prod.mk.injEq] at b
  apply ne (y 0/a)
  rw [hv,smul_smul,div_mul_cancel₀ _ na]
  funext j
  by_cases q : j=0
  · subst j
    simp [unit]
  have hj : j.val ≠ 0 := fun t => q (Fin.ext t)
  simp only [Pi.smul_apply,smul_eq_mul,unit,ite_eq_right hj,mul_zero]
  by_cases f : five j.val = false
  · exact h j f
  have z : j=1 ∨ j=10 ∨ j=11 ∨ j=19 := by
    simp [five] at f
    omega
  rcases z with rfl|rfl|rfl|rfl <;> tauto

theorem equations (h : Supported five y) (q : Relations T book y y)
    (ne : coordinates y ≠ 0) : T.Equations (y 19) (y 11) (y 10) (y 1) := by
  have f := restrict_row h q 7 (by decide)
  have g := restrict_row h q 8 (by decide)
  have k := restrict_row h q 16 (by decide)
  rw [residual.2.1] at f
  rw [residual.2.2.1] at g
  rw [residual.2.2.2] at k
  simp only [total_cons,packed,show ∀ u : ℕ → K, total u [] = 0 from fun _ => rfl,add_zero] at f g k
  change y 1 * y 1 * T.aut (y 11) + (y 1 * y 19 * T.aut (y 1) +
    (y 10 * y 10 * T.aut (y 10) + y 10 * y 11 * T.aut (y 1))) = 0 at f
  change y 1 * y 19 * T.aut (y 19) + (y 10 * y 11 * T.aut (y 19) +
    (y 11 * y 11 * T.aut (y 11) + y 19 * y 19 * T.aut (y 10))) = 0 at g
  change y 1 * y 19 * T.aut (y 11) + (y 10 * y 10 * T.aut (y 19) +
    (y 10 * y 11 * T.aut (y 11) + y 19 * y 19 * T.aut (y 1))) = 0 at k
  unfold Twist.Equations
  split
  · rename_i zero
    have x : y 11 = 0 := by simpa [zero] using g
    have a : y 10 = 0 := by simpa [zero,x] using f
    exact ⟨x,a,fun e => ne (by simp [coordinates,zero,x,a,e])⟩
  · constructor
    · convert k using 1
      ring
    · convert g using 1
      ring

def Returns (T : Twist K) (y : Space K) :=
  Supported five y ∧ ∃ d : Direction K, ∃ s : K, s ≠ 0 ∧ coordinates y = s • T.ray d

theorem conclude [CharP K 2] {a : K} (na : a ≠ 0) (hv : v = a • unit K 0)
    (ne : ∀ s : K, y ≠ s • v)
    (p : Relations T book v y) (q : Relations T book y y) : Returns T y := by
  have h := five_support (six_support na hv p) q
  exact ⟨h,(T.decode _ _ _ _).mp (equations h q (nontrivial_block na h hv ne))⟩

theorem conditional [CharP K 2] (cert : ∀ j < 1024, test book j = true)
    (r : List (Generator K)) {a : K} (na : a ≠ 0)
    (h : word T r (unit K 0) = a • unit K 0) : Returns T (word T r (unit K 1)) :=
  conclude na h (separate T r)
    (preserve cert r (seed bounded cert 0 (.inl rfl)))
    (preserve cert r (seed bounded cert 1 (.inr rfl)))

end PartialEFT.Suzuki.Return
