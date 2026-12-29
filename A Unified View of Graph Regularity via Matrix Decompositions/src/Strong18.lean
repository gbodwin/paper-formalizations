import Construct18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Compress
open Learn Oracle
variable {V : Type} [Fintype V] [Nonempty V]

def fine (k : ℕ) (η : ℝ) := η / ((4:ℝ)^tower k k)^2

theorem strong (G : Graph V) (ht : 0 < total G.adj) {η B K : ℝ} (he : 0 < η)
    (find : Mat V → Cut V) (hk : 0 ≤ K) (oracle : Guarantee find K)
    {k : ℕ} (hp : 0 < k) (promise : ∃ d, Pseudo G.adj d (tower k (k+1)) B)
    (en : B ≤ Real.sqrt k * η) :
    let s := tower k (k+1)
    let δ := fine k η
    let F := options G η δ find s true (tower k k)
    F.Nonempty ∧ ∀ p ∈ F, ∀ C, Within (p.2.2 ∘ pilot G.adj δ find s) C →
      tests (G.adj - (result G ht δ find s p).adj) C ≤ (8*K+14)*η := by
  intro s δ F
  have hs : 0 < s := (Nat.zero_le _).trans_lt (tower_mono k (Nat.lt_succ_self k))
  have hd : 0 < δ := by unfold δ fine; positivity
  have small : ((4:ℝ)^tower k k)^2 * δ = η := mul_div_cancel₀ _ (by positivity)
  have enough : B ≤ Real.sqrt s * δ := by
    have h := mul_le_mul_of_nonneg_right (tower_scale k k) hd.le
    change ((4:ℝ)^tower k k)^2 * Real.sqrt k * δ ≤ Real.sqrt s * δ at h
    rw [mul_right_comm,small,mul_comm η] at h
    exact en.trans h
  let f := pilot G.adj δ find s
  let e := weights G.adj δ find s
  let Q := quotient G f
  obtain ⟨q,Y,hy,h⟩ := proxy f hs promise enough
  refine ⟨strong_plans Q hp hd.le en small.le q Y (hy _)
    (by rw [show Q.adj = _ from quotient_adj G f]; exact h),?_⟩
  intro p hP C hC
  let H := build Q p
  have u : ∀ D, Within p.2.2 D → tests (Q.adj - H.adj) D ≤ 14*η := (mem_filter.mp hP).2
  obtain ⟨D,hD,le⟩ := tests_extend (weights_pos G ht δ find s) f (Q.adj-H.adj) p.2.2 C hC
  have v := le.trans (u D hD)
  rw [extend_sub,show Q.adj = push G.adj f from quotient_adj G f,← lift_adj (weights_pos G ht δ find s)] at v
  change tests (extend e f (push G.adj f) - (result G ht δ find s p).adj) C ≤ 14*η at v
  have w : ∀ C, |rect (G.adj - extend e f (push G.adj f)) C| ≤ 8*K*δ :=
    pilot_bound G ht hd find hk oracle hs promise enough
  have a := many (Nat.le_of_lt_succ p.1.isLt) (by positivity) w C
  have t := triangle (G.adj - extend e f (push G.adj f))
    (extend e f (push G.adj f) - (result G ht δ find s p).adj) C
  rw [sub_add_sub_cancel] at t
  exact t.trans ((add_le_add a v).trans_eq (by
    rw [← mul_assoc,mul_comm _ (8*K),mul_assoc,small]
    ring))

end GraphRegularity.Compress
