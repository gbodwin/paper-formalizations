import Source.Growth
noncomputable section
namespace Directed.Source
open Finset Maker

theorem theorem4 {c : ℝ} (h : Rate UniformBound c) : Rate VertexBound c := by
  obtain ⟨A,a,N,s⟩ := h
  have l (n : ℕ) : n ≤ budget n := by unfold budget; nlinarith
  have u (n : ℕ) (hn : 6 ≤ n) : budget n ≤ n^3 := by
    unfold budget
    nlinarith [Nat.mul_le_mul_right (n^2) hn]
  obtain ⟨m,r⟩ := a 1
  have one := tier_one c 3
  refine ⟨_,grow a (by linarith : 1 ≤ 8*tier c 3) l u,max N m,?_⟩
  intro n hn t V _ G p w hv hp hw total
  have ax := (r (budget n) ((by omega : m ≤ n).trans (l n))).1
  have hA := one_le_mul_of_one_le_of_one_le ax (tier_one c (t+3))
  have z := s (budget n) ((by omega : N ≤ n).trans (l n)) (t+3)
  have g : budget (Fintype.card V) ≤ budget n := by unfold budget; gcongr
  have y : 2*(4*∑ x, w x) ≤ (2:ℝ)^(t+3) := by rw [pow_add]; linarith
  have j : UniformBound (budget (Fintype.card V)) (2*(4*∑ x, w x))
      (A (budget n) * tier c (t+3)) :=
    fun U _ H k hk => fun k0 k1 e v => z U H k (hk.trans g) k0 k1 e (v.trans y)
  obtain ⟨X,tX,cost⟩ := reduce_unit G hp hw (by linarith : 0 ≤ 2*(A (budget n)*tier c (t+3)))
    (reduce_uniform hA j)
  have nn : 0 ≤ bill p w := sum_nonneg (fun x _ => mul_nonneg (hp x) (hw x))
  refine ⟨X,tX,cost.trans (mul_le_mul_of_nonneg_left ?_ nn)⟩
  calc
    _ ≤ 4*(2*(A (budget n)*(tier c t * tier c 3))) := by gcongr; exact tier_add _ _ _
    _ = _ := by ring

def OrderRate (e : ℝ) : Prop :=
  ∃ A, Mild A ∧ ∃ N, ∀ n ≥ N, ∀ W : ℝ, VertexBound n W (A n * tier e (rounds n))

theorem theorem3 {c : ℝ} (hc : 0 ≤ c) (h : Rate VertexBound c) : OrderRate (c/(1+c)) := by
  obtain ⟨A,a,N,s⟩ := h
  obtain ⟨m,r⟩ := a 1
  have u (n : ℕ) (_ : 6 ≤ n) : n ≤ n^3 := by exact Nat.le_self_pow (by decide) _
  refine ⟨_,grow a (by norm_num : (1:ℝ) ≤ 4) (fun n => le_refl n) u,max N m,?_⟩
  intro n hn W V _ G p w hv hp hw _
  let x := tier (c/(1+c)) (rounds n)
  have hx : 1 ≤ x := tier_one _ _
  have xp : 0 < x := by linarith
  obtain ⟨b,e,l⟩ := ratio_tier hc (rounds n)
  have z := s n (by omega) b
  have ax := (r n (by omega)).1
  have y : (Fintype.card V:ℝ)/(2*x) ≤ 2^b := by
    apply (div_le_iff₀ (by positivity)).mpr
    have q : (Fintype.card V:ℝ) ≤ 2^rounds n := by exact_mod_cast hv.trans Nat.lt_log2_self.le
    have t : (Fintype.card V:ℝ) ≤ x * 2^b := q.trans e
    linarith [show 0 ≤ x * 2^b by positivity]
  have j : VertexBound (Fintype.card V) ((Fintype.card V:ℝ)/(2*x)) (A n * tier c b) :=
    fun U _ H f v hu f0 v0 t => z U H f v (hu.trans hv) f0 v0 (t.trans y)
  obtain ⟨X,tX,cost⟩ := self_reduce G hp hw hx j
  have nn : 0 ≤ bill p w := sum_nonneg (fun v _ => mul_nonneg (hp v) (hw v))
  refine ⟨X,tX,cost.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) nn)⟩
  · change 4*x ≤ 4*A n*x
    gcongr; linarith
  change 2*(A n*tier c b) ≤ 4*A n*x
  have q : A n*tier c b ≤ A n*x := mul_le_mul_of_nonneg_left l (by linarith)
  nlinarith
end Directed.Source
