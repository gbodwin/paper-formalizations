import OptimalInner.Transfer
import OptimalInner.Rigidity
import OptimalInner.RealBudget

/-! An integral sequence for the spanner product. The parameter m is
fixed after the budget is given, and T is the unbounded power of two. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

theorem dyadic (u : ℕ) : u < 2^u := by
  induction u with
  | zero => decide
  | succ u ih => rw [pow_succ]; omega

theorem choose_scale (C : ℕ) :
    ∃ m c : ℕ, 1319141376*C ≤ m ∧ 128 ≤ c ∧ c = 4*m^3 ∧
    ∀ M : ℕ, ∃ T d : ℕ, M < T ∧ 2056*c*m^2 ≤ T ∧
      Attach.Size m (m*c^2*T) (m*c^4*T^2) d ∧ d*m^3 ≤ m*c^2*T := by
  obtain ⟨s,hs⟩ : ∃ s : ℕ, 1319141376*C+128 ≤ s := ⟨_,le_rfl⟩
  obtain ⟨m,em⟩ : ∃ m : ℕ, m = 2^s := ⟨_,rfl⟩
  let c := 4*m^3
  have hm : s < m := by rw [em]; exact dyadic s
  have mpos : 1 ≤ m := by omega
  have mpow : m ≤ m^3 := by simpa using Nat.pow_le_pow_right mpos (by decide : 1 ≤ 3)
  have big : 128 ≤ c := by unfold c; omega
  refine ⟨m,c,by omega,big,rfl,?_⟩
  intro M
  obtain ⟨u,hu⟩ : ∃ u : ℕ, M+2056*c*m^2+(7*s+4) ≤ u := ⟨_,le_rfl⟩
  let T := 2^u
  let d := 7*s+4+u
  have ht : u < T := dyadic u
  have dt : d ≤ 2*T := by
    unfold d
    omega
  have power : m*c^2*T = 2^d := by
    have eq : d = s+(2+3*s)*2+u := by unfold d; omega
    unfold c T
    rw [em,eq,pow_add,pow_add,pow_mul,pow_add,Nat.mul_comm 3 s,pow_mul]
    rfl
  refine ⟨T,d,by omega,by omega,
    ⟨mpos,by unfold d; omega,power,by ring⟩,?_⟩
  have mc : 2*m^3 ≤ m*c^2 := by
    have emp : m^3 ≤ m^7 := Nat.pow_le_pow_right mpos (by decide)
    unfold c
    linarith only [emp,Nat.zero_le (m^7)]
  calc
    d*m^3 ≤ (2*T)*m^3 := Nat.mul_le_mul_right _ dt
    _ = (2*m^3)*T := by ring
    _ ≤ _ := Nat.mul_le_mul_right T mc

theorem short_inner {m ν f d c T : ℕ} (v : Attach.Size m ν f d)
    (ef : f = m*c^4*T^2) (et : 2056*c*m^2 ≤ T) :
    8*c^3*Attach.length m ν f d ≤ m*c^6*T^3 := by
  have dep : Attach.D m ν d ≤ 128*m^2*f := by exact_mod_cast (Attach.depth_bounds v).2
  have sq : 1 ≤ m^2 := Nat.one_le_pow 2 m v.mpos
  have bound : Attach.length m ν f d ≤ 257*m^2*f := by
    unfold Attach.length
    linarith only [dep,Nat.mul_le_mul_right f sq]
  calc
    _ ≤ 8*c^3*(257*m^2*f) := Nat.mul_le_mul_left _ bound
    _ = m*c^6*T^2*(2056*c*m^2) := by rw [ef]; ring
    _ ≤ m*c^6*T^2*T := Nat.mul_le_mul_left _ et
    _ = _ := by ring

theorem sizes {m c T : ℕ} (hm : 0 < m) (hc : 128 ≤ c) (ht : 0 < T) :
    2*T^3 < m*c^4*T^3 ∧ 32*c^2*T^3 < m*c^6*T^3 := by
  have cp : 0 < c := by omega
  have c4 : c ≤ c^4 := by simpa using Nat.pow_le_pow_right cp (by decide : 1 ≤ 4)
  have many : 32 < m*c^4 := by have := Nat.mul_le_mul_right (c^4) hm; omega
  refine ⟨Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos ht 3),?_⟩
  have bound := Nat.mul_lt_mul_of_pos_right many (pow_pos cp 2)
  rw [show m*c^4*c^2 = m*c^6 by ring] at bound
  exact Nat.mul_lt_mul_of_pos_right bound (pow_pos ht 3)

end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

def coefficient (m c : ℕ) := 322056 * 128^3 * 16 * m^12 * c^40

variable {m ν f d ψ T k c : ℕ} {a r h : ℤ}

theorem large_order (A : Assignment m ν (c:ℤ) h) (g : Good m ν f d ψ a r c h)
    (ta : (T:ℤ) ≤ a) : T ≤ (graph A g).nodes.card := by
  have hr : 4 ≤ r := g.rad.symm ▸ radius_pos g.cp g.hp
  have ha : 1 ≤ a := by have := g.large; omega
  have a3 : a ≤ a^3 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 3)
  have ar := le_mul_of_one_le_right (show 0 ≤ a^3 by omega) (show 1 ≤ r by omega)
  have lower : T ≤ (vertices a r).card := by
    have eq := vertices_exact hr g.large
    have h : (T:ℤ) ≤ ((vertices a r).card:ℤ) := by linarith only [ta,ha,a3,ar,eq]
    exact_mod_cast h
  have ip : 0 < (Attach.vertices m ν f d).card := Finset.card_pos.mpr
    ⟨_,Attach.root_mem g.inner (true,A.port 0)⟩
  rw [order_exact]
  exact lower.trans ((Nat.le_mul_of_pos_right _ ip).trans (Nat.le_add_right _ _))

theorem growth (A : Assignment m ν (c:ℤ) h) (g : Good m ν f d ψ a r c h)
    (ec : c = 4*m^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : m^2*ψ = ν^3) (ea : a = 8*r*k) (en : ν = m*c^2*T) (ek : k = m*c^4*T^3) :
    (graph A g).nodes.card ≤ coefficient m c*T^17 := by
  have up := order_upper A g (by exact_mod_cast ec) eh lg (by exact_mod_cast ep)
  let R := 16*(c:ℤ)^3*ν
  have rle : r ≤ R := by
    rw [g.rad,radius]
    exact mul_le_mul_of_nonneg_left (show h ≤ (ν:ℤ) by omega)
      (mul_nonneg (by decide) (pow_nonneg g.cp.le 3))
  have ale : a ≤ 8*R*k := by
    rw [ea]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rle (by decide))
      (Int.natCast_nonneg _)
  have apos : 0 ≤ a := by have := g.rp; have := g.large; omega
  have prod := mul_le_mul (pow_le_pow_left₀ apos ale 3) rle g.rp.le
    (pow_nonneg (apos.trans ale) 3)
  have res : ((graph A g).nodes.card:ℤ) ≤ ((coefficient m c*T^17:ℕ):ℤ) := by
    calc
      _ ≤ _ := up
      _ = 322056*(a^3*r)*m*ν^4 := by ring
      _ ≤ 322056*((8*R*k)^3*R)*m*ν^4 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Int.natCast_nonneg _) _)
        apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
        exact mul_le_mul_of_nonneg_left prod (by decide)
      _ = _ := by
        unfold R coefficient
        rw [en,ek]
        push_cast
        ring
  exact_mod_cast res

end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

theorem fixed_budget (C : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, ∃ (m ν : ℕ) (G : Graph (Point (Base m ν))) (δ : ℕ),
      M < G.nodes.card ∧ G.nodes.card^3 ≤ K*δ^17 ∧
      ∀ s : Saved m ν, s.card ≤ C*G.nodes.card →
      ∃ x y L, Travel G.adj x y L ∧ ∀ n, Travel (Kept G s) x y n → L+δ < n := by
  obtain ⟨m,c,budget,hc,ec,family⟩ := choose_scale C
  have cp : 0 < c := by omega
  have hm : 0 < m := by by_contra! bad; rw [show m = 0 by omega] at ec; simp at ec; omega
  have coeff : 0 < coefficient m c := by
    unfold coefficient
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hm _)) (pow_pos cp _)
  refine ⟨coefficient m c ^ 3,pow_pos coeff _,?_⟩
  intro M
  obtain ⟨T,d,ht,et,inner,lg⟩ := family M
  let ν := m*c^2*T
  let f := m*c^4*T^2
  let ψ := m*c^6*T^3
  let k := m*c^4*T^3
  let h := (ν:ℤ)-1
  let r := radius (c:ℤ) h
  let a := 8*r*(k:ℤ)
  have hc' : 128 ≤ (c:ℤ) := by exact_mod_cast hc
  have cp' : 0 < (c:ℤ) := by omega
  have hp : 0 < h := by
    have hn : 2 ≤ ν := by
      change 2 ≤ m*c^2*T
      rw [inner.power]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) inner.dpos
    unfold h
    omega
  have eh : h+1 = (ν:ℤ) := by unfold h; omega
  have tp : 0 < T := by omega
  have hr : 4 ≤ r := radius_pos cp' hp
  obtain ⟨gap,pipe⟩ := sizes hm hc tp
  have low : T ≤ T^3 := by simpa using Nat.pow_le_pow_right tp (by decide : 1 ≤ 3)
  have tk : T ≤ (k:ℤ) := by unfold k; omega
  have kp : 1 ≤ (k:ℤ) := by omega
  have le : 8*r ≤ a := by
    unfold a
    exact le_mul_of_one_le_right (by omega) kp
  have ta : (T:ℤ) ≤ a := by
    unfold a
    exact tk.trans (le_mul_of_one_le_left (by omega) (by omega))
  have fit : 4*r*((k:ℤ)+1) ≤ a := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left kp (show 0 ≤ r by omega)]
  have even : ∃ u, k = 2*u := by
    refine ⟨m*(2*m^3)*c^3*T^3,?_⟩
    unfold k
    rw [ec]
    ring
  have pipepos : 0 < ψ := by unfold ψ; omega
  have g : Good m ν f d ψ a r c h := ⟨inner,cp',hp,rfl,le,pipepos⟩
  have ep : m^2*ψ = ν^3 := by unfold ψ ν; ring
  have small : 8*(c:ℤ)^3*(Attach.length m ν f d:ℤ) ≤ ψ := by
    exact_mod_cast short_inner inner rfl et
  obtain ⟨A⟩ := assignment_exists (m := m) (ν := ν) cp' hp (by exact_mod_cast ec) eh
  have large := ht.trans_le (large_order A g ta)
  have up := growth A g ec eh lg ep (k := k) (T := T) rfl rfl rfl
  refine ⟨m,ν,graph A g,T^3,large,?_,?_⟩
  · calc
      _ ≤ _ := Nat.pow_le_pow_left up 3
      _ = _ := by ring
  · intro s few
    have rigid := rigidity A g hc' even (δ := T^3) (by exact_mod_cast pipe) small
    exact transfer A g (by exact_mod_cast ec) eh lg (by exact_mod_cast ep)
      le_rfl fit budget gap rigid few

end OptimalInner.Obstacle

/-! Theorem 1.3, in the same author-confirmed order of quantifiers as
Theorem 1.5. The graph and order may depend on the fixed budget C.
Kept intersects the supplied set of unordered edges with the graph. -/
namespace OptimalInner
open Obstacle Pipe

def IsSpanner {m ν : ℕ} (G : Graph (Point (Base m ν))) (s : Saved m ν) (δ : ℝ) :=
  ∀ x y L, Travel G.adj x y L → ∃ n, Travel (Kept G s) x y n ∧ (n:ℝ) ≤ L+δ

theorem theorem_1_3 (C : ℝ) (_hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ (m ν : ℕ) (G : Graph (Point (Base m ν))),
      M < G.nodes.card ∧
      ∀ s : Saved m ν, (s.card:ℝ) ≤ C*G.nodes.card →
        ∀ δ : ℝ, IsSpanner G s δ → 0 < δ ∧ (G.nodes.card:ℝ)^3 < K*δ^17 := by
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨K,hK,fam⟩ := Obstacle.fixed_budget c
  have pos : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨K,pos,?_⟩
  intro M
  obtain ⟨m,ν,G,b,large,order,cost⟩ := fam M
  refine ⟨m,ν,G,large,?_⟩
  intro s few δ upper
  have limit : s.card ≤ c*G.nodes.card := by
    exact_mod_cast (few.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _)))
  obtain ⟨x,y,L,ref,lower⟩ := cost s limit
  obtain ⟨n,w,le⟩ := upper x y L ref
  have lt : (L:ℝ)+b < n := by exact_mod_cast lower n w
  have above : (b:ℝ) < δ := by linarith only [le,lt]
  have sz : (G.nodes.card:ℝ)^3 ≤ K*(b:ℝ)^17 := by exact_mod_cast order
  exact ⟨lt_of_le_of_lt (Nat.cast_nonneg _) above,
    sz.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ above
      (Nat.cast_nonneg _) (by decide : (17:ℕ) ≠ 0)) pos)⟩

end OptimalInner
