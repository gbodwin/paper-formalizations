import ReachabilityPreservers.Collisions

namespace ReachabilityPreservers.Parabola
open Finset

abbrev Point := ℕ × ℕ × ℕ

def pt (j x y : ℕ) : Point := (j+1,x,y)
def line (a : Point) (j : ℕ) := pt j (a.2.1 + j*a.1) (a.2.2 + j*a.1^2)
def cost (W i j x y : ℕ) := y + j*i^2 + 2*i*(W-x)
def src (W M : ℕ) (a : Point) : Point := (0,a.1,cost W a.1 0 a.2.1 a.2.2 % M)
def arc (a : Point) (j : ℕ) := (line a j, line a (j+1))
def family (q w h : ℕ) := range q ×ˢ (range w ×ˢ range h)
def demands (A : Finset Point) (W M l : ℕ) := A.image fun a => (src W M a, line a l)
def grid (A : Finset Point) (W M l : ℕ) :=
  (A.image fun a => (src W M a,line a 0)) ∪
  ((A ×ˢ range l).image fun z => arc z.1 z.2)

theorem cost_step (W i j x y d q : ℕ) (hi : i < q) (hd : d < q) (hw : x+d ≤ W) :
    cost W i j x y ≤ cost W i (j+1) (x+d) (y+d^2) ∧
    cost W i (j+1) (x+d) (y+d^2) ≤ cost W i j x y + q^2 ∧
    (cost W i (j+1) (x+d) (y+d^2) = cost W i j x y ↔ d = i) := by
  unfold cost
  have eq : W - x = W - (x+d) + d := by omega
  rw [eq]
  rcases le_total i d with h|h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have b : u^2 ≤ q^2 := Nat.pow_le_pow_left (by omega) _
    refine ⟨by nlinarith,by nlinarith,?_,?_⟩
    · intro e
      have : u^2 = 0 := by nlinarith
      simp at this
      omega
    · intro e
      have : u = 0 := by omega
      rw [this]
      ring
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have b : u^2 ≤ q^2 := Nat.pow_le_pow_left (by omega) _
    refine ⟨by nlinarith,by nlinarith,?_,?_⟩
    · intro e
      have : u^2 = 0 := by nlinarith
      simp at this
      omega
    · intro e
      have : u = 0 := by omega
      rw [this]
      ring

theorem line_step (a : Point) (j : ℕ) :
    line a (j+1) = pt (j+1) ((a.2.1+j*a.1)+a.1) ((a.2.2+j*a.1^2)+a.1^2) := by
  simp only [line,add_mul,one_mul,add_assoc]

variable {A : Finset Point} {W M l q : ℕ} {H : Graph Point}

theorem line_reach {a : Point} (ha : a ∈ A) (W M l : ℕ) :
    Reach (grid A W M l) (src W M a) (line a l) := by
  suffices ∀ j, j ≤ l → Reach (grid A W M l) (src W M a) (line a j) from this l le_rfl
  intro j
  induction j with
  | zero => exact fun _ => .single (mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩))
  | succ j ih =>
    intro hj
    exact (ih (by omega)).tail (mem_union_right _ (mem_image.mpr
      ⟨(a,j),mem_product.mpr ⟨ha,mem_range.mpr hj⟩,rfl⟩))

def tight (H : Graph Point) (a : Point) (j : ℕ) (x y : ℕ) : Prop :=
  x = a.2.1 + j*a.1 → y = a.2.2 + j*a.1^2 → ∀ k < j, arc a k ∈ H

def invariant (H : Graph Point) (W M q : ℕ) (a z : Point) : Prop :=
  z = src W M a ∨
  ∃ j x y b, z = pt j x y ∧ b % M = (src W M a).2.2 ∧
    b ≤ cost W a.1 j x y ∧ cost W a.1 j x y ≤ b + j*q^2 ∧
    (cost W a.1 j x y = b → tight H a j x y)

theorem trace {a z : Point} (hi : a.1 < q)
    (data : ∀ u ∈ A, u.1 < q ∧ u.2.1 + l*u.1 ≤ W)
    (sub : H ⊆ grid A W M l) (r : Reach H (src W M a) z) :
    invariant H W M q a z := by
  induction r with
  | refl => exact .inl rfl
  | @tail u v _ he ih =>
    rcases mem_union.mp (sub he) with e|e
    · obtain ⟨c,_,eq⟩ := mem_image.mp e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases ih with hs|⟨j,x,y,b,hz,_⟩
      · obtain ⟨eq1,eq2⟩ := Prod.mk.inj (congrArg Prod.snd hs)
        refine .inr ⟨0,c.2.1,c.2.2,cost W a.1 0 c.2.1 c.2.2,by simp [line],?_,le_rfl,by simp,?_⟩
        · change c.1 = a.1 at eq1
          rw [← eq1]
          exact eq2
        · intro _ _ _ k hk
          omega
      · simp [src,pt] at hz
    obtain ⟨⟨c,j⟩,hc,eq⟩ := mem_image.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hc,hj⟩ := mem_product.mp hc
    obtain ⟨hd,hw⟩ := data c hc
    have lt : j+1 ≤ l := mem_range.mp hj
    rcases ih with hs|⟨i,x,y,b,hz,hb,h1,h2,h3⟩
    · simp [src,line,pt] at hs
    simp only [line,pt,Prod.mk.injEq,Nat.succ.injEq] at hz
    obtain ⟨rfl,rfl,rfl⟩ := hz
    have step := cost_step W a.1 j (c.2.1+j*c.1) (c.2.2+j*c.1^2) c.1 q hi hd
      (by nlinarith [Nat.mul_le_mul_right c.1 lt])
    obtain ⟨lo,up,iff⟩ := step
    refine .inr ⟨j+1,_,_,b,line_step c j,hb,h1.trans lo,up.trans ?_,?_⟩
    · nlinarith
    intro z
    have old := h3 (by omega)
    have dir : c.1 = a.1 := iff.mp (by omega)
    intro ex ey k hk
    rw [dir] at ex ey
    simp only [add_mul,one_mul] at ex ey
    have cx : c.2.1 = a.2.1 := by omega
    have cy : c.2.2 = a.2.2 := by omega
    have ca : c = a := Prod.ext dir (Prod.ext cx cy)
    subst c
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
    · exact old rfl rfl k l
    · exact he

end ReachabilityPreservers.Parabola
