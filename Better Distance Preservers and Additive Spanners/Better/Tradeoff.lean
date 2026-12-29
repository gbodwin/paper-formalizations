import Better.Extension
namespace Better.Balls
universe u
variable {n E r q ε : ℝ} {K : ℕ}

def Supports (K : ℕ) (n E r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ q : ℝ, 1 ≤ q ∧ n^2 ≤ r^3*q^5*E ∧
    ∀ b Q k : ℕ, 0 < b → 8*r ≤ (b:ℝ)^3 → (Q:ℝ) ≤ q → E ≤ k → Batch.{u} K k b Q

def Tradeoff (ε C : ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
    1 ≤ E → E ≤ (Fintype.card V : ℝ)^(1/3:ℝ) →
    ∃ (H : SimpleGraph V) (d : ℕ), H ≤ G ∧
      (∀ x y, H.edist x y ≤ G.edist x y + d) ∧
      (H.edgeSet.ncard : ℝ) ≤ C*Fintype.card V*E ∧
      (d : ℝ) ≤ C*(Fintype.card V : ℝ)^ε*R (Fintype.card V) E

theorem rounded (he : 1 ≤ E) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (bal : n^2 ≤ r^3*q^5*E) :
    ∃ b Q k : ℕ, 0 < b ∧ 0 < Q ∧ 0 < k ∧ 8*r ≤ (b:ℝ)^3 ∧ (b:ℝ)^3 ≤ 4096*r ∧
      (Q:ℝ) ≤ q ∧ E ≤ k ∧ (k:ℝ) ≤ 2*E ∧
      256*n^2 ≤ ((b:ℝ)^3)^3*(Q:ℝ)^5*k := by
  let b := ⌈8*r^(1/3:ℝ)⌉₊
  let Q := ⌊q⌋₊
  let k := ⌈E⌉₊
  have ep : 0 < E := by linarith
  have rp : 0 < r := by linarith
  have root : 1 ≤ r^(1/3:ℝ) := Real.one_le_rpow hr (by norm_num)
  have lb : 8*r^(1/3:ℝ) ≤ b := Nat.le_ceil _
  have ub : (b:ℝ) ≤ 16*r^(1/3:ℝ) := by
    unfold b
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*r^(1/3:ℝ) by positivity)]
  have lo : 512*r ≤ (b:ℝ)^3 := by
    simpa only [mul_pow,third rp.le,show (8:ℝ)^3=512 by norm_num] using
      pow_le_pow_left₀ (by positivity) lb 3
  have hi : (b:ℝ)^3 ≤ 4096*r := by
    simpa only [mul_pow,third rp.le,show (16:ℝ)^3=4096 by norm_num] using
      pow_le_pow_left₀ (by positivity) ub 3
  have lq : 1 ≤ (Q:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff q).mpr hq
  have le : E ≤ k := Nat.le_ceil _
  have qq : q ≤ 2*(Q:ℝ) := by unfold Q at *; linarith [Nat.lt_floor_add_one q]
  have bp : 0 < (b:ℝ) := by linarith
  have kp : 0 < (k:ℝ) := by linarith
  refine ⟨b,Q,k,by exact_mod_cast bp,by exact_mod_cast lq,by exact_mod_cast kp,
    by linarith,hi,Nat.floor_le (by linarith),le,?_,?_⟩
  · unfold k
    linarith [Nat.ceil_lt_add_one ep.le]
  calc
    _ ≤ 256*(r^3*(2*(Q:ℝ))^5*E) :=
      mul_le_mul_of_nonneg_left (bal.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) qq 5) (by positivity))
        ep.le)) (by norm_num)
    _ = 8192*(r^3*(Q:ℝ)^5*E) := by ring
    _ ≤ 512^3*(r^3*(Q:ℝ)^5*E) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (512*r)^3*(Q:ℝ)^5*E := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) lo 3) (by positivity)) le ep.le (by positivity)

theorem slack_bound {D a : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (slack : 1 ≤ ε*a)
    (hd : (D:ℝ)^(2*a) ≤ n) : (D:ℝ)^2 ≤ n^ε := by
  have np : 0 < n := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) ha.ne').mp
  rw [← pow_mul,← Real.rpow_mul_natCast np.le]
  exact hd.trans (Real.self_le_rpow_of_one_le hn slack)

theorem tradeoff (R : ℝ → ℝ → ℝ) (hε : 0 < ε) (K : ℕ)
    (reg : ∀ n E : ℝ, 1 ≤ n → 1 ≤ E → E ≤ n^(1/3:ℝ) → Supports.{u} K n E (R n E)) :
    ∃ C : ℝ, 0 < C ∧ Tradeoff.{u} ε C R := by
  obtain ⟨a,ha,slack⟩ := epsilon_index hε
  let A := 2*a
  let B := K+internalK A
  let U := (1+2*B)*4^A
  let T : ℕ := 112+16*(256*112)*17
  let C : ℝ := 2*(U:ℝ)+4096*(T:ℝ)+1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro V inst G E he range
  let N := Fintype.card V
  have hn : 0 < N := by
    by_contra! bad
    change E ≤ (N:ℝ)^(1/3:ℝ) at range
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] at range
    linarith
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  obtain ⟨hr,q,hq,bal,bd⟩ := reg N E hn' he range
  obtain ⟨b,Q,k,hb,hQ,hk,lr,ur,uq,lk,uk,al⟩ := rounded he hr hq bal
  obtain ⟨Z,hz,sp,ok⟩ := speed_exists (N := N) hb hQ hk (by exact_mod_cast al)
  have hA : 0 < A := by unfold A; omega
  obtain ⟨D,hd,dn,dil⟩ := choose_dilation hn hA
  have batch : Batch.{u} B k b Q := by
    intro W inst G P sm lim extra
    obtain ⟨H,le,dist,cost⟩ := bd b Q k hb lr uq lk G P sm lim extra
    exact ⟨H,le,dist,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _)))⟩
  have aux : Internal.{u} N B (internalFactor D) k :=
    Internal.enlarge (internal_proved hA hk dil) (Nat.le_add_left _ _)
  obtain ⟨H,⟨sub,dist⟩,cost⟩ := scaled_spanner G hA hb hz dil sp ok batch aux
  refine ⟨H,_,sub,dist,?_,?_⟩
  · have sz : H.edgeSet.ncard ≤ U*N*k := by
      have h : 1+2*B*k ≤ (1+2*B)*k := by rw [add_mul]; omega
      exact cost.trans ((Nat.mul_le_mul_right _ h).trans (by unfold U N; ring_nf; exact le_rfl))
    have tmp : (H.edgeSet.ncard:ℝ) ≤ (U:ℝ)*N*k := by exact_mod_cast sz
    apply tmp.trans
    calc
      _ ≤ (U:ℝ)*N*(2*E) := mul_le_mul_of_nonneg_left uk (by positivity)
      _ = 2*(U:ℝ)*N*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 2*(U:ℝ) ≤ C by unfold C; linarith [(Nat.cast_nonneg (α := ℝ) T)]) (by positivity))
        (by linarith)
  · have err : ErrorBound b D (internalFactor D) ≤ T*b^3*D^2 := by
      have s := Nat.mul_le_mul_left (16*(256*112*D)*b^3) (show multiplicity D ≤ 17*D by
        unfold multiplicity; omega)
      have t := Nat.mul_le_mul_left (112*b^3) (Nat.le_self_pow (by decide : 2 ≠ 0) D)
      unfold ErrorBound allowance reachCost internalFactor radiusCost T
      nlinarith only [s,t]
    have tmp : (ErrorBound b D (internalFactor D) : ℝ) ≤ (T:ℝ)*b^3*D^2 := by exact_mod_cast err
    have loss := slack_bound (D := D) hn' ha slack (by unfold A at dn; exact_mod_cast dn)
    apply tmp.trans
    calc
      _ ≤ (T:ℝ)*(4096*R N E)*(N:ℝ)^ε :=
        mul_le_mul (mul_le_mul_of_nonneg_left ur (by positivity)) loss (by positivity)
          (by have hr' : 0 < R N E := by linarith
              positivity)
      _ = 4096*(T:ℝ)*(N:ℝ)^ε*R N E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 4096*(T:ℝ) ≤ C by unfold C; linarith [Nat.cast_nonneg (α := ℝ) U]) (by positivity))
        (by change 0 ≤ R N E; linarith)
end Better.Balls
