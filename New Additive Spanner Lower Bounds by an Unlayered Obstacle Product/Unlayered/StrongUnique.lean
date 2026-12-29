import Unlayered.Signed
namespace Unlayered.Base
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {x y : V → ℤ} {W : Set (ℤ × ℤ)}
  {s z t : V} {v : ℤ × ℤ} {k : ℕ}

theorem first_forced (hg : Generated G x y W) (hW : Strong W) (hv : v ∈ W)
    (hpos : 0 < v.1) (e : G.Adj s z) (p : G.Walk z t) (hl : p.length+1 ≤ k)
    (hx : x t-x s = (k : ℤ)*v.1) (hy : y t-y s = (k : ℤ)*v.2) :
    x z-x s = v.1 ∧ y z-y s = v.2 := by
  obtain ⟨n,hn,u,d,hu,hd,h₁,h₂⟩ := signed_steps hg p
  obtain ⟨w,b,hw,hb,h₃,h₄⟩ := sign_step hg e
  have h := forced hW hv hpos (Fin.cons w u) (Fin.cons b d)
    (by intro j;cases j using Fin.cases <;> simp [hw,hu])
    (by intro j;cases j using Fin.cases <;> simp [hb,hd])
    (by omega : 0 < k) (by omega)
    (by simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,h₁,h₃,sub_add_sub_cancel']
        exact_mod_cast hx)
    (by simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,h₂,h₄,sub_add_sub_cancel']
        exact_mod_cast hy) 0
  simp only [Fin.cons_zero] at h
  rw [h.1,h.2,one_mul] at h₃ h₄
  exact ⟨by exact_mod_cast h₃.symm,by exact_mod_cast h₄.symm⟩

/-- Uniqueness with signed strong convexity alone and nonzero direction. -/
theorem strong_unique
    (hinj : ∀ u w, x u = x w → y u = y w → u = w)
    (hg : Generated G x y W) (hW : Strong W) (hv : v ∈ W) (hpos : 0 < v.1)
    (p : G.Walk s t) (hx : x t-x s = (p.length : ℤ)*v.1)
    (hy : y t-y s = (p.length : ℤ)*v.2) (q : G.Walk s t)
    (hq : q.length ≤ p.length) : q = p := by
  induction p with
  | nil => cases q <;> simp_all
  | @cons s z t e p ih =>
    have h := first_forced hg hW hv hpos e p le_rfl hx hy
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hx hy
    cases q with
    | nil =>
      have hh : 0 < ((p.length : ℤ)+1)*v.1 := by positivity
      exfalso;linarith
    | @cons _ z' _ e' q =>
      have hh := first_forced hg hW hv hpos e' q hq (by rw [Walk.length_cons];push_cast;linarith) (by rw [Walk.length_cons];push_cast;linarith)
      have he := hinj z' z (by omega) (by omega)
      subst z'
      rw [ih (by omega) (by omega) q (by simpa using hq)]

end Unlayered.Base
