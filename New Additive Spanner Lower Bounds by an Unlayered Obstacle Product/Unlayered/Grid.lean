import Unlayered.StrongUnique
import Mathlib.Data.Fintype.Prod

namespace Unlayered.Grid
open SimpleGraph Base

abbrev Cell (w h : ℕ) := Fin w × Fin h
abbrev Vec := ℤ × ℤ

variable {w h : ℕ} {W : Set Vec} {r : ℤ}
def x (s : Cell w h) : ℤ := (s.1.val : ℤ) + 1
def y (s : Cell w h) : ℤ := (s.2.val : ℤ) + 1

theorem size (w h : ℕ) : Fintype.card (Cell w h) = w*h := by
  simp [Cell,Fintype.card_prod]

theorem ext (u v : Cell w h) (hx : x u = x v) (hy : y u = y v) : u = v := by
  apply Prod.ext <;> apply Fin.ext
  · unfold x at hx; omega
  · unfold y at hy; omega

theorem cell {a b : ℤ} (ha : 1 ≤ a) (ha' : a ≤ w) (hb : 1 ≤ b) (hb' : b ≤ h) :
    ∃ u : Cell w h, x u = a ∧ y u = b := by
  refine ⟨(⟨(a-1).toNat, by omega⟩,⟨(b-1).toNat,by omega⟩),?_⟩
  simp only [x,y]
  omega

def Start (r : ℤ) (s : Cell w h) := 2*x s ≤ r ∧ 2*y s ≤ h
def OnRay (s : Cell w h) (v : Vec) (i : ℕ) (u : Cell w h) :=
  x u = x s + i*v.1 ∧ y u = y s + i*v.2

/-- Exactly the consecutive in-box pairs on the generated rays. -/
def Directed (r : ℤ) (W : Set Vec) (a b : Cell w h) :=
  ∃ s : Cell w h, Start r s ∧ ∃ v ∈ W, ∃ i : ℕ, OnRay s v i a ∧ OnRay s v (i+1) b

def graph (w h : ℕ) (r : ℤ) (W : Set Vec) : SimpleGraph (Cell w h) :=
  fromRel (Directed r W)

structure Conditions (w h : ℕ) (r : ℤ) (W : Set Vec) : Prop where
  wide : 4*r ≤ w
  shape : ∀ v ∈ W, r ≤ 2*v.1 ∧ v.1 ≤ r ∧ 0 ≤ v.2 ∧ 2*(w : ℤ)*v.2 ≤ h*v.1
  convex : Strong W

theorem direction {a b : Cell w h} (e : Directed r W a b) :
    (x b - x a, y b - y a) ∈ W := by
  obtain ⟨s,_,v,hv,i,⟨ha,hb⟩,⟨hc,hd⟩⟩ := e
  rw [hc,hd,ha,hb,Nat.cast_add,Nat.cast_one]
  convert hv using 1
  apply Prod.ext <;> dsimp only <;> ring

theorem generated : Generated (graph w h r W) x y W := by
  intro a b e
  exact ((fromRel_adj _ _ _).mp e).2.imp direction direction

variable {s t : Cell w h} {v : Vec}

theorem ray_walk (hs : Start r s) (hv : v ∈ W) (hx : 0 < v.1) (hy : 0 ≤ v.2)
    {k : ℕ} (ht : OnRay s v k t) :
    ∃ p : (graph w h r W).Walk s t, p.length = k := by
  have h₁ : 1 ≤ x s := by unfold x; omega
  have h₂ : 1 ≤ y s := by unfold y; omega
  induction k generalizing t with
  | zero =>
    have he : t = s := ext _ _ (by simpa using ht.1) (by simpa using ht.2)
    subst t
    exact ⟨.nil,rfl⟩
  | succ k ih =>
    obtain ⟨ht₁,ht₂⟩ := ht
    simp only [Nat.cast_succ,add_mul,one_mul] at ht₁ ht₂
    have hw : x t ≤ w := by unfold x; omega
    have hh : y t ≤ h := by unfold y; omega
    have hk : 0 ≤ (k : ℤ) := by omega
    obtain ⟨u,hu,hv'⟩ := cell (w := w) (h := h) (a := x s + k*v.1) (b := y s + k*v.2)
      (by linarith [mul_nonneg hk hx.le]) (by omega)
      (by linarith [mul_nonneg hk hy]) (by omega)
    obtain ⟨p,hp⟩ := ih ⟨hu,hv'⟩
    have e : (graph w h r W).Adj u t := by
      apply (fromRel_adj _ _ _).mpr
      refine ⟨fun he => ?_,.inl ⟨s,hs,v,hv,k,⟨hu,hv'⟩,?_⟩⟩
      · subst u; omega
      · unfold OnRay
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using And.intro ht₁ ht₂
    exact ⟨p.append e.toWalk,by simp [hp]⟩

/-- Concrete finite base graph. The ray hits the target band, is maximal,
and admits precisely one walk of length at most k. -/
theorem canonical (hg : Conditions w h r W) (hs : Start r s) (hv : v ∈ W) :
    ∃ (k : ℕ) (t : Cell w h) (p : (graph w h r W).Walk s t),
      OnRay s v k t ∧ p.length = k ∧ 0 < k ∧
      (w : ℤ)-r ≤ x t ∧ (w : ℤ) < x t + v.1 ∧
      (w : ℤ) ≤ 2*k*r ∧ (k : ℤ)*r ≤ 2*w ∧
      ∀ q : (graph w h r W).Walk s t, q.length ≤ k → q = p := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hg.shape _ hv
  have ha : 1 ≤ x s := by unfold x; omega
  have hb : 1 ≤ y s := by unfold y; omega
  obtain ⟨l,hl,ht,ht',hy,hy',hm,hk,hk'⟩ :=
    endpoint hg.wide ha hs.1 hb hs.2 h₁ h₂ h₃ h₄
  obtain ⟨t,hx,hy⟩ := cell (w := w) (h := h) (a := x s+l*v.1)
    (by have := hg.wide; have hss := hs.1; omega) ht' hy hy'
  have hr : OnRay s v l.toNat t := by
    unfold OnRay
    rw [Int.toNat_of_nonneg hl.le]
    exact ⟨hx,hy⟩
  obtain ⟨p,hp⟩ := ray_walk hs hv (by have := hs.1; omega) h₃ hr
  refine ⟨l.toNat,t,p,hr,hp,by omega,by omega,by linarith,?_,?_,?_⟩
  · rwa [Int.toNat_of_nonneg hl.le]
  · rwa [Int.toNat_of_nonneg hl.le]
  · intro q hq
    apply strong_unique ext generated hg.convex hv (by have := hs.1; omega) p _ _ q (by omega)
    · rw [hp,Int.toNat_of_nonneg hl.le]; omega
    · rw [hp,Int.toNat_of_nonneg hl.le]; omega

end Unlayered.Grid
