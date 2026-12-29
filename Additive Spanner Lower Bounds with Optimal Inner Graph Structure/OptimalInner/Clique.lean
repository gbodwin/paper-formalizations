import OptimalInner.Graph
import OptimalInner.Expansion

/-! Claims 5.1 and 5.2. A clique edge is indexed by its copy, incoming
port and outgoing port. The two parts of the biclique are disjoint. -/
namespace OptimalInner.Clique
open Outer

abbrev Key := Vertex × ℤ × ℤ
abbrev End := Vertex × Bool × ℤ

def pair (e : Key) : Finset End := {(e.1,false,e.2.1),(e.1,true,e.2.2)}

theorem pair_inj : Function.Injective pair := by
  rintro ⟨p,x,y⟩ ⟨q,w,z⟩ h
  have he := congrArg (fun s : Finset End => (s : Set End)) h
  simp only [pair,Finset.coe_insert,Finset.coe_singleton] at he
  rcases Set.pair_eq_pair_iff.mp he with h | h
  · simp only [Prod.mk.injEq] at h ⊢
    tauto
  · simp at h

def turn (d : Label) (i : ℕ) : Key :=
  (atV d (i+1),(arc d i).2,(arc d (i+1)).2)

def order (b : Bool) (x y : ℤ) := (coord x y (!b),coord x y b)

theorem turn_order (d : Label) (i : ℕ) :
    (turn d i).2 = order (atV d (i+1)).side d.2.1 d.2.2 := by
  simp only [turn,arc,order,atV,track,follow,side_advance,Bool.not_not]

variable {a r : ℤ} {D : Finset (ℤ × ℤ)} {d e : Label} {i j : ℕ}

theorem decode (hr : 0 < r) (ha : 8*r ≤ a) (valid : Valid r D)
    (hd : d ∈ family a r D) (he : e ∈ family a r D) (eq : turn d i = turn e j) :
    d = e ∧ i = j := by
  have meet : atV d (i+1) = atV e (j+1) := congrArg Prod.fst eq
  have dirsEq := congrArg Prod.snd eq
  rw [turn_order,turn_order,meet] at dirsEq
  have same : d.2 = e.2 := by
    cases h : (atV e (j+1)).side <;> rw [h] at dirsEq
    · exact Prod.ext (Prod.mk.inj dirsEq).2 (Prod.mk.inj dirsEq).1
    · exact dirsEq
  obtain ⟨⟨sd,zd⟩,-⟩ := family_iff.mp hd
  obtain ⟨⟨se,-⟩,-⟩ := family_iff.mp he
  obtain ⟨hx,hy⟩ := valid _ zd
  unfold atV at meet
  rw [← same] at meet
  obtain ⟨ep,en⟩ := recover hr hx hy (start_info hr ha sd).1 (start_info hr ha se).1 meet
  exact ⟨Prod.ext ep same,Nat.succ.inj en⟩

noncomputable def demand (a r : ℤ) (d : Label) : Finset Key :=
  (Finset.range (steps a r d - 1)).image (turn d)

theorem claim_5_1 (hr : 0 < r) (ha : 8*r ≤ a) (valid : Valid r D) :
    (family a r D : Set Label).PairwiseDisjoint (demand a r) := by
  intro d hd e he ne
  apply Finset.disjoint_left.mpr
  intro t h h'
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,-,eq⟩ := Finset.mem_image.mp h'
  exact ne (decode hr ha valid hd he eq.symm).1

theorem claim_5_2 (hr : 0 < r) (ha : 8*r ≤ a) (valid : Valid r D)
    (hd : d ∈ family a r D) :
    (demand a r d).card + 1 = steps a r d ∧
    a ≤ 4*r*(((demand a r d).card : ℤ)+1) := by
  have lower := (family_iff.mp hd).2
  have pos : 0 < steps a r d := by
    by_contra! fail
    rw [show steps a r d = 0 by omega,Nat.cast_zero,mul_zero] at lower
    omega
  have inj : Function.Injective (turn d) := fun _ _ eq => (decode hr ha valid hd hd eq).2
  have count : (demand a r d).card+1 = steps a r d := by
    rw [demand,Finset.card_image_of_injective _ inj,Finset.card_range]
    omega
  refine ⟨count,?_⟩
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,count]
  exact lower

end OptimalInner.Clique

/-! Lemmas 5.3 and 5.4 after contraction. For the second estimate it suffices
to contract a simple path in the expanded support. For the first, the walk
must retain all traversals, even loops later removed in taking that path. -/
namespace OptimalInner.Clique
open Outer

variable {a r : ℤ} {D : Finset (ℤ × ℤ)} {d : Label}
variable {π : ℕ → Vertex} {n ψ len : ℕ} {support : Finset Key}

structure Projection (a r : ℤ) (D : Finset (ℤ × ℤ)) (d : Label)
    (π : ℕ → Vertex) (n : ℕ) : Prop where
  walk : ∀ i < n, Edge a r D (π i) (π (i+1))
  start : π 0 = d.1
  stop : π n = atV d (steps a r d)

theorem project (G : Realization a r D) (hd : d ∈ family a r D)
    (p : Projection a r D d π n) (cost : ψ*n + support.card ≤ len) :
    ψ*steps a r d + support.card ≤ len := by
  have le : steps a r d ≤ n := by
    by_cases h : n ≤ steps a r d
    · exact (G.shortest d hd n π p.walk p.start p.stop h).1.ge
    · omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left ψ le) _).trans cost

theorem missing (d : Label) (a r : ℤ) (support : Finset Key) :
    (demand a r d \ support).card ≤
      ((Finset.range (steps a r d - 1)).filter (fun i => turn d i ∉ support)).card := by
  let s := (Finset.range (steps a r d - 1)).filter (fun i => turn d i ∉ support)
  have sub : demand a r d \ support ⊆ s.image (turn d) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h₁
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h₂⟩,rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem detour (hr : 0 < r) (ha : 8*r ≤ a) (valid : Valid r D)
    (hd : d ∈ family a r D) (p : Projection a r D d π n) (price : ℕ → ℕ)
    (cost : ψ*n + (∑ i ∈ Finset.range (n-1), price i) ≤ len)
    (positive : ∀ i, i+1 < n → 1 ≤ price i)
    (direct : ∀ i, i+1 < n → π i = atV d i → π (i+1) = atV d (i+1) →
      π (i+2) = atV d (i+2) → price i = 1 → turn d i ∈ support) :
    ψ*(steps a r d + 1) + steps a r d ≤ len ∨
    ψ*steps a r d + (demand a r d).card + (demand a r d \ support).card ≤ len := by
  by_cases short : n ≤ steps a r d
  · right
    obtain ⟨rfl',eq⟩ := (realize hr ha valid).shortest d hd n π p.walk p.start p.stop short
    subst n
    have each : ∀ i ∈ Finset.range (steps a r d - 1),
        1 + (if turn d i ∉ support then 1 else 0) ≤ price i := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h := positive i (by omega)
      split
      · next absent =>
        have ne : price i ≠ 1 := fun e => absent (direct i (by omega)
          (eq i (by omega)) (eq _ (by omega)) (eq _ (by omega)) e)
        omega
      · omega
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at sum
    simp at sum
    have h₁ := (claim_5_2 hr ha valid hd).1
    have h₂ := missing d a r support
    omega
  · left
    have hsum : n-1 ≤ ∑ i ∈ Finset.range (n-1), price i := by
      calc
        _ = ∑ _i ∈ Finset.range (n-1), (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          positive i (by have := Finset.mem_range.mp hi; omega)
    exact (Nat.add_le_add (Nat.mul_le_mul_left ψ (by omega : steps a r d+1 ≤ n))
      (le_trans (by omega : steps a r d ≤ n-1) hsum)).trans cost

end OptimalInner.Clique

/-! Theorem 1.5, page 15. Explicit budget-dependent parameter family.
The premise on N is the count of biclique vertices and subdivision interiors. -/
namespace OptimalInner.Clique
open Outer

variable {a r b t C ψ N : ℤ}

theorem order_bound (hr : 4 ≤ r) (ha : 8*r ≤ a)
    (ht : 1 ≤ t) (eψ : ψ = 32*t)
    (order : N ≤ 2*((alphabet r).card : ℤ)*(vertices a r).card +
      (ψ-1)*((undirected a r (dirs r)).card : ℤ)) :
    N ≤ 68*t*a^3*r^2 := by
  have ap : 0 ≤ a := by omega
  have rp : 0 ≤ r := by omega
  have edge := (theorem_4_1 hr ha).2.2.1.2
  have h₁ := mul_le_mul_of_nonneg_right (alphabet_size hr).2
    (Int.natCast_nonneg (vertices a r).card)
  rw [vertices_exact hr ha] at order h₁
  have h₂ := mul_le_mul_of_nonneg_left edge (show 0 ≤ ψ-1 by omega)
  have h₃ := mul_le_mul_of_nonneg_right ht (mul_nonneg (pow_nonneg ap 3) (sq_nonneg r))
  rw [eψ] at order h₂
  linarith only [order,h₁,h₂,h₃,mul_nonneg (pow_nonneg ap 3) (sq_nonneg r)]

theorem scale (ht : 1 ≤ t) (hc : 0 ≤ C) (big : 285212672*C < b)
    (er : r = b*t^2) (ea : a = 32*t*r) (order : N ≤ 68*t*a^3*r^2)
    (hr : 4 ≤ r) :
    32*C*N < ((family a r (dirs r)).card : ℤ) ∧
    N ≤ 2228224*b^5*t^14 ∧ 32*r*t ≤ a ∧ t < 32*t := by
  have tr : 0 < t := by omega
  have rb : 0 < b := by omega
  have rp : 0 < r := by omega
  have ha : 8*r ≤ a := by linarith [mul_le_mul_of_nonneg_right ht rp.le]
  refine ⟨?_,?_,by linarith,by omega⟩
  · have low := (unstriped_paths hr ha).1
    have H := mul_le_mul_of_nonneg_left order hc
    rw [ea,er] at low H ⊢
    have pos := mul_pos (pow_pos rb 5) (pow_pos tr 14)
    have strict := mul_lt_mul_of_pos_right big pos
    linarith only [H,low,strict]
  · rw [ea,er] at order
    linarith only [order]

end OptimalInner.Clique
