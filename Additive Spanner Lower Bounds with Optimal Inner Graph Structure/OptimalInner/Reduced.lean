import OptimalInner.Pipe
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reduce to full crossings separated by positive inner walks. The
hypothesis on incidence is proved independently for each construction. -/
namespace OptimalInner.Pipe
variable {V : Type}

def Cross (B : Bundle V) (u v : V) :=
  ∃ e ∈ B.active, (u = B.tail e ∧ v = B.head e) ∨ (u = B.head e ∧ v = B.tail e)

def Single (B : Bundle V) := ∀ x y z, Cross B x y → Cross B y z → x = z

inductive Plan (B : Bundle V) (R : V → V → Prop) : V → V → ℕ → ℕ → ℕ → Prop
  | stop {x y k} : Travel R x y k → Plan B R x y 0 k k
  | move {x u v y k m l n} : Travel R x u k → Cross B u v → Plan B R v y m l n →
      (0 < m → 0 < l) → Plan B R x y (m+1) k (k+B.ψ+n)

variable {B : Bundle V} {R : V → V → Prop} {x y z : V} {m l n : ℕ}

def Can (B : Bundle V) (R : V → V → Prop) (z x : V) (n : ℕ) :=
  ∃ m k r, r ≤ n ∧ Plan B R x z m k r

theorem prepend_inner (e : R x y) (h : Can B R z y n) : Can B R z x (n+1) := by
  obtain ⟨m,k,r,le,plan⟩ := h
  cases plan with
  | stop w => exact ⟨_,_,_,Nat.succ_le_succ le,.stop (Travel.prepend e w)⟩
  | move w p t pos => exact ⟨_,_,_,by omega,.move (Travel.prepend e w) p t pos⟩

theorem prepend_cross (single : Single B) (e : Cross B x y) (h : Can B R z y n) :
    Can B R z x (n+B.ψ) := by
  obtain ⟨m,k,r,le,plan⟩ := h
  by_cases ok : 0 < m → 0 < k
  · exact ⟨_,_,_,by omega,.move (Travel.stay _ _) e plan ok⟩
  have hn : 0 < m := by by_contra fail; exact ok (fun a => (fail a).elim)
  have hk : k = 0 := by omega
  subst k
  cases plan with
  | stop => omega
  | move w p t _ =>
    obtain ⟨π,rfl,rfl,-⟩ := w
    obtain rfl := single _ _ _ e p
    exact ⟨_,_,_,by omega,t⟩

theorem reduce (single : Single B) (sym : ∀ u v, R u v → R v u)
    (w : Travel (B.Edge R) (.inl x) (.inl z) n) : Can B R z x n := by
  have rev : ∀ u v, B.Edge R u v → B.Edge R v u := by
    rintro u v (h | ⟨a,b,rfl,rfl,e⟩)
    · exact Or.inl (B.link_symm h)
    · exact Or.inr ⟨b,a,rfl,rfl,sym _ _ e⟩
  have cl : B.Closed (Can B R z) := by
    constructor
    · rintro v k t le ⟨m,i,r,le',p⟩
      exact ⟨m,i,r,le'.trans le,p⟩
    · intro e he k h
      exact prepend_cross single ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩ h
    · intro e he k h
      exact prepend_cross single ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩ h
  exact B.contract _ cl (fun u v e _ => prepend_inner (sym u v e))
    (Travel.reverse rev w) ⟨0,0,0,le_rfl,.stop (Travel.stay _ _)⟩

structure Sections (B : Bundle V) (R : V → V → Prop) (x z : V) (m l n : ℕ) where
  enter : ℕ → V
  leave : ℕ → V
  price : ℕ → ℕ
  first : enter 0 = x
  last : leave m = z
  initial : price 0 = l
  inner : ∀ i ≤ m, Travel R (enter i) (leave i) (price i)
  cross : ∀ i < m, Cross B (leave i) (enter (i+1))
  positive : ∀ i, 0 < i → i < m → 0 < price i
  length : B.ψ*m + (∑ i ∈ Finset.range (m+1), price i) = n

theorem pack (p : Plan B R x z m l n) : Nonempty (Sections B R x z m l n) := by
  induction p with
  | @stop x y k w =>
    exact ⟨⟨fun _ => x,fun _ => y,fun _ => k,rfl,rfl,rfl,fun _ _ => w,
      fun _ hi => by omega,fun _ _ hi => by omega,by simp⟩⟩
  | @move x u v y k m l n w e _ pos ih =>
    obtain ⟨s⟩ := ih
    refine ⟨⟨fun i => Nat.casesOn i x s.enter,fun i => Nat.casesOn i u s.leave,
      fun i => Nat.casesOn i k s.price,rfl,s.last,rfl,?_,?_,?_,?_⟩⟩
    · rintro (_|i) hi
      · exact w
      · exact s.inner i (by omega)
    · rintro (_|i) hi
      · rw [← s.first] at e
        exact e
      · exact s.cross i (by omega)
    · rintro (_|i) hp hi
      · omega
      · change 0 < s.price i
        by_cases h : i = 0
        · rw [h,s.initial]; exact pos (by omega)
        · exact s.positive i (by omega) (by omega)
    · rw [Finset.sum_range_succ',Nat.mul_succ]
      change B.ψ*m+B.ψ+((∑ i ∈ Finset.range (m+1),s.price i)+k) = _
      have := s.length
      omega

theorem internal_cost (s : Sections B R x z m l n) :
    B.ψ*m + (∑ i ∈ Finset.range (m-1), s.price (i+1)) ≤ n := by
  apply le_trans _ s.length.le
  rw [Finset.sum_range_succ']
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.le_add_right _ _)
  apply Finset.sum_le_sum_of_subset
  exact Finset.range_mono (by omega)

end OptimalInner.Pipe
