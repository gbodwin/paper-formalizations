import Unlayered.LPBoundary
import Unlayered.Product
import Unlayered.InnerGrid
namespace Unlayered.ZeroResidual
open Grid SimpleGraph Inner InnerGrid Product.Config LP
noncomputable section
variable {w h c : ℕ}
abbrev G (w h c : ℕ) := graph w h (c^102 : ℕ) (W c)
variable (hg : Conditions w h (c^102 : ℕ) (W c))

theorem tail_walk (a : Index w h (c^102) (W c)) (i : ℕ) (hi : i ≤ len hg a) :
    ∃ p : (G w h c).Walk (point hg a i) (target hg a), p.length = len hg a-i := by
  have ht := trace_walk (G := G w h c) (fun j => point hg a (i+j)) (len hg a-i)
    (fun j hj => step_adj hg a (by omega : i+j < len hg a))
  rw [Nat.add_sub_of_le hi,last_point] at ht
  exact ht

theorem two (a : Index w h (c^102) (W c)) : 2 ≤ len hg a := by
  have hs := (spec hg a).choose_spec.2.2.2.2.2.1
  have ha : 1 ≤ x a.1.val := by unfold x;omega
  have hb := a.1.property.1
  have hw := hg.wide
  by_contra! h
  have ht : (len hg a : ℤ) ≤ 1 := by omega
  linarith only [hs,ha,hb,hw,mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg (c^102))]

def ray (s : Cell w h) (hs : Start (c^102 : ℕ) s) (i : ℤ) (hi : Valid c i) :
    Index w h (c^102) (W c) :=
  (⟨s,hs⟩,⟨(X ((c:ℤ)^102) c i,Y c i),by
    change _ ∈ (W c : Set Vec)
    rw [exact_set];exact ⟨i,hi,rfl⟩⟩)

theorem strict_zero (hc : 3 ≤ c) (hh : 10 ≤ h) :
    ∃ (a : Index w h (c^102) (W c)) (s : Cell w h),
    Start (c^102 : ℕ) s ∧ a.2.val = (X ((c:ℤ)^102) c 2,Y c 2) ∧
    (G w h c).Reachable s (target hg a) ∧ (G w h c).dist s (target hg a) = len hg a ∧
    x (target hg a)-x s-(len hg a:ℤ)*X ((c:ℤ)^102) c 2 = 0 ∧
    y (target hg a)-y s-(len hg a:ℤ)*Y c 2 = -1 := by
  have hr := radius (by omega : 2 ≤ (c:ℤ))
  have ht : 6 ≤ ((c^102 : ℕ):ℤ) := by rw [Nat.cast_pow];linarith [sq_nonneg (c:ℤ)]
  have hw := hg.wide
  obtain ⟨u,hx,hy⟩ := cell (w := w) (h := h) (a := 3) (b := 1) (by decide) (by omega) (by decide) (by omega)
  obtain ⟨s,sx,sy⟩ := cell (w := w) (h := h) (a := 3) (b := 2) (by decide) (by omega) (by decide) (by omega)
  obtain ⟨v,vx,vy⟩ := cell (w := w) (h := h) (a := 1) (b := 5) (by decide) (by omega) (by decide) (by omega)
  let a := ray u (c := c) (by unfold Start;omega) 2 ⟨by decide,by omega⟩
  let b := ray s (c := c) (by unfold Start;omega) 1 ⟨by decide,by omega⟩
  let d := ray v (c := c) (by unfold Start;omega) 3 ⟨by decide,by omega⟩
  have ha := coords hg a (two hg a)
  have hb := coords hg b (show 1 ≤ len hg b by have := two hg b;omega)
  have hd := coords hg d (show 1 ≤ len hg d by have := two hg d;omega)
  have he := coords hg d (two hg d)
  simp only [a,b,d,ray,OnRay,X,hx,hy,vx,vy,sx,sy,Nat.cast_ofNat,Nat.cast_one] at ha hb hd he
  have eq : point hg b 1 = point hg d 1 := by
    apply Grid.ext <;> dsimp only [b,d,ray,X] <;> linarith only [hb.1,hb.2,hd.1,hd.2,twiceY c 1,twiceY c 3]
  have eq' : point hg d 2 = point hg a 2 := by
    apply Grid.ext <;> dsimp only [d,a,ray,X] <;> linarith only [ha.1,ha.2,he.1,he.2,twiceY c 2,twiceY c 3]
  have e₁ := step_adj hg b (show 0 < len hg b by have := two hg b;omega)
  have e₂ := step_adj hg d (show 1 < len hg d from two hg d)
  rw [first_point,eq] at e₁
  rw [eq'] at e₂
  obtain ⟨p,hp⟩ := tail_walk hg a 2 (two hg a)
  let q : (G w h c).Walk s (target hg a) := .cons e₁ (.cons e₂ p)
  have hq : q.length = len hg a := by change p.length+1+1 = _;have := two hg a;omega
  obtain ⟨tx,ty⟩ := (spec hg a).choose_spec.1
  change x (target hg a) = x u + _ * X _ _ 2 at tx
  change y (target hg a) = y u + _ * Y _ 2 at ty
  refine ⟨a,s,by unfold Start;omega,rfl,q.reachable,?_,by omega,by omega⟩
  apply le_antisymm ((dist_le q).trans_eq hq)
  obtain ⟨z,hz⟩ := q.reachable.exists_walk_length_eq_dist
  rw [← hz]
  have hsup := (walk_support (by linarith [sq_nonneg (c:ℤ)] : 2*(c:ℤ) ≤ (c:ℤ)^102)
    (show Valid (c:ℤ) 2 from ⟨by decide,by omega⟩) generated_inner z).1
  by_contra! hn
  have hle : (z.length:ℤ)+1 ≤ len hg a := by omega
  have hpos : 1 ≤ X ((c:ℤ)^102) c 2 := by unfold X;linarith [sq_nonneg (c:ℤ)]
  have hnn := (Y_bounds (show Valid (c:ℤ) 2 from ⟨by decide,by omega⟩)).1
  linarith only [hsup,tx,ty,hx,hy,sx,sy,hpos,hnn,mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ X ((c:ℤ)^102) c 2),mul_le_mul_of_nonneg_right hle hnn]

theorem actual_negative (hc : 2 ≤ c) (hh : 4 ≤ h) :
    ∃ (a : Index w h (c^102) (W c)) (s : Cell w h),
    Start (c^102 : ℕ) s ∧ a.2.val = (X ((c:ℤ)^102) c 1,Y c 1) ∧
    (G w h c).Reachable s (target hg a) ∧
    let b := x (target hg a)-x s-((G w h c).dist s (target hg a):ℤ)*X ((c:ℤ)^102) c 1
    b < 0 ∧ ∃ v, optimal ((c:ℤ)^102) c 1 b v ∧ dot (domain c) v (fun q => (qy c 1 q : ℝ)) < 0 := by
  have hr := radius (by omega : 2 ≤ (c:ℤ))
  have ht : 4 ≤ ((c^102 : ℕ):ℤ) := by rw [Nat.cast_pow];linarith [sq_nonneg (c:ℤ)]
  have hw := hg.wide
  obtain ⟨u,hx,hy⟩ := cell (w := w) (h := h) (a := 1) (b := 2) (by decide) (by omega) (by decide) (by omega)
  obtain ⟨s,sx,sy⟩ := cell (w := w) (h := h) (a := 2) (b := 1) (by decide) (by omega) (by decide) (by omega)
  let a := ray u (c := c) (by unfold Start;omega) 1 ⟨by decide,by omega⟩
  let b := ray s (c := c) (by unfold Start;omega) 1 ⟨by decide,by omega⟩
  let d := ray u (c := c) (by unfold Start;omega) 2 ⟨by decide,by omega⟩
  have hb := coords hg b (show 1 ≤ len hg b by have := two hg b;omega)
  have hd := coords hg d (show 1 ≤ len hg d by have := two hg d;omega)
  simp only [b,d,ray,OnRay,X,hx,hy,sx,sy,Nat.cast_one] at hb hd
  have eq : point hg b 1 = point hg d 1 := by
    apply Grid.ext <;> dsimp only [b,d,ray,X] <;> linarith only [hb.1,hb.2,hd.1,hd.2,twiceY c 1,twiceY c 2]
  have e₁ := step_adj hg b (show 0 < len hg b by have := two hg b;omega)
  have e₂ := step_adj hg d (show 0 < len hg d by have := two hg d;omega)
  rw [first_point,eq] at e₁
  rw [first_point] at e₂
  let q : (G w h c).Walk s (target hg a) := .cons e₁ (.cons e₂.symm (walk hg a))
  refine ⟨a,s,by unfold Start;omega,rfl,q.reachable,?_⟩
  obtain ⟨z,hz⟩ := q.reachable.exists_walk_length_eq_dist
  dsimp only
  rw [← hz]
  obtain ⟨tx,ty⟩ := (spec hg a).choose_spec.1
  change x (target hg a) = x u + _ * X _ _ 1 at tx
  change y (target hg a) = y u + _ * Y _ 1 at ty
  have hr' : 2*(c:ℤ) ≤ (c:ℤ)^102 := by linarith [sq_nonneg (c:ℤ)]
  have hi : Valid (c:ℤ) 1 := ⟨le_rfl,by omega⟩
  have hsup := (walk_support hr' hi generated_inner z).1
  have hpos : 0 < X ((c:ℤ)^102) c 1 := by unfold X;omega
  have hn := (Y_bounds hi).1
  have hle : (len hg a:ℤ) ≤ z.length := le_of_mul_le_mul_right
    (by linarith only [tx,ty,hx,hy,sx,sy,hsup]) (add_pos_of_pos_of_nonneg hpos hn)
  have hneg : x (target hg a)-x s-(z.length:ℤ)*X ((c:ℤ)^102) c 1 < 0 := by
    linarith only [tx,hx,sx,mul_le_mul_of_nonneg_right hle hpos.le]
  obtain ⟨v,hv,_⟩ := dominates hr' hi generated_inner z
  exact ⟨hneg,v,hv,LPBoundary.negative_endpoint (by omega) (by exact_mod_cast hneg) hv.1⟩
end
end Unlayered.ZeroResidual
