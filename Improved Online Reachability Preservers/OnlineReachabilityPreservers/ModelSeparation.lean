import OnlineReachabilityPreservers.OnlineSharp
import OnlineReachabilityPreservers.StrongAdversary

/-! Polynomial separation after Theorem 3, with the demand range explicit. -/
namespace OnlineReachabilityPreservers

private theorem separation_power {x y t a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 1 ≤ t) (ha : 1/30 ≤ a) (room : t^30*x ≤ y^2) :
    t*x^a ≤ y^(2*a) := by
  have pos : 0 < t := zero_lt_one.trans_le ht
  have base : t ≤ (t^30)^a := by
    rw [← Real.rpow_natCast_mul pos.le]
    simpa using Real.rpow_le_rpow_of_exponent_le ht (show (1:ℝ) ≤ (30:ℕ)*a by
      push_cast
      linarith)
  calc
    t*x^a ≤ (t^30)^a*x^a := mul_le_mul_of_nonneg_right base (by positivity)
    _ = (t^30*x)^a := (Real.mul_rpow (by positivity) hx.le).symm
    _ ≤ (y^2)^a := Real.rpow_le_rpow (by positivity) room (by linarith)
    _ = _ := by rw [← Real.rpow_natCast_mul hy.le]; norm_num

/-- The rounded bound is smaller by a factor proportional to t whenever
both p²/n and n²/p are at least t³⁰. -/
theorem rounded_model_gap {n p t : ℝ} (hn : 0 < n) (hp : 0 < p) (ht : 1 ≤ t)
    (low : t^30*n ≤ p^2) (high : t^30*p ≤ n^2) :
    t*(n+n^(18/25:ℝ)*p^(14/25:ℝ)+n^(3/5:ℝ)*p^(7/10:ℝ)) ≤
      3*(n*p)^(2/3:ℝ) := by
  have first : t*n ≤ (n*p)^(2/3:ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (separation_power (a := 1/3) hn hp ht (by norm_num) low)
      (Real.rpow_nonneg hn.le (2/3))
    rw [mul_assoc, ← Real.rpow_add hn, show (1/3:ℝ)+2/3 = 1 by norm_num,
      Real.rpow_one, mul_comm (p ^ _), show (2:ℝ)*(1/3) = 2/3 by norm_num,
      ← Real.mul_rpow hn.le hp.le] at h
    exact h
  have second : t*(n^(18/25:ℝ)*p^(14/25:ℝ)) ≤ (n*p)^(2/3:ℝ) := by
    have h := separation_power (a := 4/75) hn hp ht (by norm_num) low
    calc
      _ = (t*n^(4/75:ℝ))*(n^(2/3:ℝ)*p^(14/25:ℝ)) := by
        rw [show (18/25:ℝ) = 4/75+2/3 by norm_num, Real.rpow_add hn]
        ring
      _ ≤ p^(2*(4/75:ℝ))*(n^(2/3:ℝ)*p^(14/25:ℝ)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hp, show (2:ℝ)*(4/75)+14/25 = 2/3 by norm_num,
          Real.mul_rpow hn.le hp.le]
  have third : t*(n^(3/5:ℝ)*p^(7/10:ℝ)) ≤ (n*p)^(2/3:ℝ) := by
    have h := separation_power (a := 1/30) hp hn ht le_rfl high
    calc
      _ = (t*p^(1/30:ℝ))*(n^(3/5:ℝ)*p^(2/3:ℝ)) := by
        rw [show (7/10:ℝ) = 1/30+2/3 by norm_num, Real.rpow_add hp]
        ring
      _ ≤ n^(2*(1/30:ℝ))*(n^(3/5:ℝ)*p^(2/3:ℝ)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add hn, show (2:ℝ)*(1/30)+3/5 = 2/3 by norm_num,
          Real.mul_rpow hn.le hp.le]
  rw [mul_add, mul_add]
  linarith only [first, second, third]

/-- One insertion sequence forces every legal builder to buy at least
t/C times the edge count of forward growth on *any* fixed graph with the
same parameters. In particular we may use the final graph and the very
same requests. The insertion game is feasible even for the builder that
takes every edge on arrival. -/
theorem theorem3_model_separation :
    ∃ C : ℝ, 0 < C ∧ ∀ {n p : ℕ}, 2 ≤ n → 0 < p → p ≤ n^2 →
      ∃ R : List (InsertionRequest (Fin n)), R.length = p ∧
        InsertionFeasible R ∧ (R.map InsertionRequest.pair).Nodup ∧
        InsertionBuilder R (insertedArcs R) ∧
        ∀ B, InsertionBuilder R B → ∀ G : Arcs (Fin n),
          (∀ D E, D <+: E → sinkPreserver G D ⊆ sinkPreserver G E) ∧
          ∀ D : List (Fin n × Fin n), D.length = p →
            sinkPreserver G D ⊆ G ∧ Preserves G (sinkPreserver G D) D ∧
            ∀ t : ℝ, 1 ≤ t → t^30*n ≤ (p:ℝ)^2 → t^30*p ≤ (n:ℝ)^2 →
              t*((sinkPreserver G D).card:ℝ) ≤ C*((B p).card:ℝ) := by
  obtain ⟨K,hK,upper⟩ := theorem1_rounded.{0}
  refine ⟨K*3*576,by positivity,?_⟩
  intro n p hn hp fit
  obtain ⟨R,len,ok,nd,lower⟩ := theorem3_lower hn hp fit
  refine ⟨R,len,ok,nd,insertionFeasible_builder ok,?_⟩
  intro B legal G
  obtain ⟨grow,price⟩ := upper (Fin n) G
  refine ⟨grow,?_⟩
  intro D size
  obtain ⟨sub,correct,cost⟩ := price D
  refine ⟨sub,correct,?_⟩
  intro t ht low high
  simp only [Fintype.card_fin,size] at cost
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have gap := rounded_model_gap hn' (by exact_mod_cast hp) ht low high
  have forced := lower B legal
  have pay : ((n:ℝ)*p)^(2/3:ℝ) ≤ 576*((B p).card:ℝ) := by linarith only [hn',forced]
  refine (mul_le_mul_of_nonneg_left cost (show 0 ≤ t by linarith only [ht])).trans ?_
  rw [mul_left_comm t K]
  exact (mul_le_mul_of_nonneg_left gap hK.le).trans (by
    rw [mul_assoc K 3 576, mul_assoc K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay (by norm_num)) hK.le)

/-- The same sequence of n distinct demands on the final graph, where
all of its edges are available from the beginning, witnesses the
polynomial separation in the paragraph immediately after Theorem 3. -/
theorem theorem3_diagonal_separation :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ R : List (InsertionRequest (Fin n)), R.length = n ∧
        InsertionFeasible R ∧ (R.map InsertionRequest.pair).Nodup ∧
        InsertionBuilder R (insertedArcs R) ∧
        let G := insertedArcs R n
        let D := R.map InsertionRequest.pair
        (∀ d ∈ D, Reach G d.1 d.2) ∧
        (∀ D₁ D₂, D₁ <+: D₂ → sinkPreserver G D₁ ⊆ sinkPreserver G D₂) ∧
        sinkPreserver G D ⊆ G ∧ Preserves G (sinkPreserver G D) D ∧
        ∀ B, InsertionBuilder R B →
          (n:ℝ)^(1/30:ℝ)*((sinkPreserver G D).card:ℝ) ≤ C*((B n).card:ℝ) := by
  obtain ⟨C,pos,all⟩ := theorem3_model_separation
  refine ⟨C,pos,?_⟩
  intro n hn
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨R,len,ok,nd,buys,hard⟩ := all hn (show 0 < n by omega)
    (show n ≤ n^2 by simpa only [pow_two] using Nat.le_mul_of_pos_left n (show 0 < n by omega))
  let G := insertedArcs R n
  let D := R.map InsertionRequest.pair
  have size : D.length = n := by simp [D,len]
  obtain ⟨grow,price⟩ := hard _ buys G
  obtain ⟨sub,correct,_⟩ := price D size
  have feasible : ∀ d ∈ D, Reach G d.1 d.2 := by
    intro d hd
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hd
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact reach_mono (insertedArcs_mono R (show i.val + 1 ≤ n from Nat.le_trans i.isLt len.le)) (ok i)
  refine ⟨R,len,ok,nd,buys,feasible,grow,sub,correct,?_⟩
  intro B legal
  have room : ((n:ℝ)^(1/30:ℝ))^30*n ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity), show (1/30:ℝ)*(30:ℕ) = 1 by norm_num,
      Real.rpow_one, pow_two]
  exact ((hard B legal G).2 D size).2.2 _ (Real.one_le_rpow one (by norm_num)) room room

end OnlineReachabilityPreservers
