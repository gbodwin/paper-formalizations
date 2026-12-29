import PathDiscrepancy.Hops

/-! Appendix A, p. 40. Full rectangular grid. No choices among ties. -/
namespace PathDiscrepancy.Box
open Ordered Drawing
abbrev Point := ℕ × ℕ
def inside (m : Point) (u : Point) := u.1 ≤ m.1 ∧ u.2 ≤ m.2
def near (i j : ℕ) := i = j+1 ∨ j = i+1
def adj (m : Point) (u v : Point) := inside m u ∧ inside m v ∧
  ((near u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ near u.2 v.2))
def gap (i j : ℕ) := i-j + (j-i)
def dist (u v : Point) := gap u.1 v.1 + gap u.2 v.2
variable {m s t y : Point} {p : List Point}

theorem decrease (a : inside m s) (b : inside m t) (ne : s ≠ t) :
    ∃ y, adj m s y ∧ dist s t = dist y t + 1 := by
  obtain ⟨i,j⟩ := s
  obtain ⟨k,l⟩ := t
  simp [inside] at a b ne
  rcases lt_trichotomy i k with h|h|h
  · exact ⟨(i+1,j),by simp [adj,near,inside,dist,gap]; omega⟩
  · subst k
    by_cases g : j < l
    · exact ⟨(i,j+1),by simp [adj,near,inside,dist,gap]; omega⟩
    exact ⟨(i,j-1),by simp [adj,near,inside,dist,gap]; omega⟩
  exact ⟨(i-1,j),by simp [adj,near,inside,dist,gap]; omega⟩

theorem achieve (a : inside m s) (b : inside m t) :
    ∃ q, route (adj m) s t q ∧ steps q = dist s t := by
  suffices ∀ n, ∀ v, inside m v → dist v t = n →
      ∃ q, route (adj m) v t q ∧ steps q = dist v t from this _ s a rfl
  intro n
  induction n with
  | zero =>
    intro v _ eq
    have e : v = t := by unfold dist gap at eq; exact Prod.ext (by omega) (by omega)
    subst v
    exact ⟨[t],by simp [route,steps,eq]⟩
  | succ n ih =>
    intro v hv eq
    have ne : v ≠ t := by rintro rfl; simp [dist,gap] at eq
    obtain ⟨z,hz,d⟩ := decrease hv b ne
    obtain ⟨q,hq,len⟩ := ih z hz.2.1 (by omega)
    cases q with
    | nil => simp [route] at hq
    | cons u us =>
      have e : u = z := Option.some.inj hq.1
      subst u
      exact ⟨v::z::us,⟨rfl,by simpa using hq.2.1,List.isChain_cons_cons.mpr ⟨hz,hq.2.2⟩⟩,
        by simp [steps] at len ⊢; omega⟩

theorem lipschitz (h : adj m s y) (t : Point) : dist s t ≤ dist y t + 1 := by
  obtain ⟨_,_,e⟩ := h
  unfold near at e
  unfold dist gap
  omega

theorem lower (h : route (adj m) s t p) : dist s t ≤ steps p := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at h
  | singleton u =>
    have e : u = s := Option.some.inj h.1
    have f : u = t := Option.some.inj h.2.1
    subst s t
    simp [dist,gap]
  | cons_cons u v p _ ih =>
    have e : u = s := Option.some.inj h.1
    subst s
    have a := ih v (tail_route h)
    have b := lipschitz (List.isChain_cons_cons.mp h.2.2).1 t
    simp [steps] at a ⊢
    omega

end PathDiscrepancy.Box
