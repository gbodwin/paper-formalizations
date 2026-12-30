import Odd2
import Hierarchy.HighOracle
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Finset
variable {G : Graph (Expanded F J t V)} {W : Finset (Expanded F J t V)}
  {E : Local F J V}
  (sub : ∀ x y, G.adj x y → graph F J P t E x y)

def middle (e : Bridge F J) (j : Fin (t-1)) : Expanded F J t V := .inr (.inr (e,j))
theorem apart (i) (x) (v : V) (e : Bridge F J) (j : Fin (t-1)) :
    put F J t i x v≠middle F J e j := by
  unfold put middle
  split <;> simp

theorem pin {e b : Bridge F J} {j : Fin (t-1)} {m : ℕ}
    (h : wire F J P t b m = middle F J e j) : b=e ∧ m=j.val+1 := by
  unfold wire at h
  split at h
  · unfold beginAt at h
    split at h <;> exact False.elim (apart F J _ _ _ _ _ h)
  split at h
  · obtain ⟨rfl,z⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))
    have := congrArg Fin.val z
    dsimp at this
    exact ⟨rfl,by omega⟩
  unfold endAt at h
  split at h <;> exact False.elim (apart F J _ _ _ _ _ h)

include sub in
theorem two {e : Bridge F J} {j : Fin (t-1)} {v : Expanded F J t V}
    (h : G.adj (middle F J e j) v) :
    v=wire F J P t e j.val ∨ v=wire F J P t e (j.val+2) := by
  have z := sub _ _ h
  generalize a : middle F J (V:=V) e j = u at z
  rcases z with k|k
  · cases k with
    | inner => exact False.elim (apart F J _ _ _ _ _ a.symm)
    | part =>
      obtain ⟨rfl,w⟩ := pin F J P a.symm
      exact Or.inr (by rw [w])
  cases k with
  | inner => exact False.elim (apart F J _ _ _ _ _ a.symm)
  | part =>
    obtain ⟨rfl,w⟩ := pin F J P a.symm
    exact Or.inl (by rw [Nat.succ.inj w])

include sub in
theorem spread (h : Thick G W) {e : Bridge F J} {a : ℕ} (ha : 0 < a) (hb : a<t)
    (m : wire F J P t e a ∈ W) :
    wire F J P t e (a-1) ∈ W ∧ wire F J P t e (a+1) ∈ W := by
  have x : wire F J P t e a=middle F J e ⟨a-1,by omega⟩ := by simp [wire,middle,ha.ne',hb]
  rw [x] at m
  obtain ⟨y,my,ey,ny⟩ := h _ m (wire F J P t e (a+1))
  obtain ⟨z,mz,ez,nz⟩ := h _ m (wire F J P t e (a-1))
  have a1 := two F J P sub ey
  have a2 := two F J P sub ez
  simp only [show a-1+2=a+1 by omega] at a1 a2
  exact ⟨(a1.resolve_right ny) ▸ my,(a2.resolve_left nz) ▸ mz⟩
end Tower
end
