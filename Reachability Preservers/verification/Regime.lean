import ReachabilityPreservers

/- Page 4 and Figure 1. Use the exact bounds already proved for the paper.
The lower implication can require a smaller active source set. -/
namespace ReachabilityPreservers.Regime

variable {n p s k : ℕ}
noncomputable def extremal (n p s : ℕ) := RP (Fin n) p s

structure Domain (n p s : ℕ) : Prop where
  order : 2 ≤ n
  demands : 0 < p
  sources : 0 < s
  size : s ≤ n
  cap : p ≤ s*n

theorem linear (small : p*s ≤ k*n) : extremal n p s ≤ (3+k)*n := by
  have x := rp_one (V := Fin n) p s
  rw [Fintype.card_fin] at x
  unfold extremal
  rw [add_mul]
  apply x.trans
  apply Nat.add_le_add_left
  have a : n*(p*s) ≤ (k*n)^2 := by
    calc
      _ ≤ n*(k*n) := Nat.mul_le_mul_left _ small
      _ = k*n^2 := by ring
      _ ≤ k^2*n^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = _ := by ring
  rw [sq] at a
  exact (Nat.sqrt_le_sqrt a).trans (Nat.sqrt_eq _).le

theorem small_source (small : s^3 ≤ n) (prod : n ≤ p*s) (ps : 0 < s) :
    n^4*s^6 ≤ p^9 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s^9 by positivity)
  calc
    _ = n^4*(s^3)^5 := by ring
    _ ≤ n^4*n^5 := by gcongr
    _ = n^9 := by ring
    _ ≤ (p*s)^9 := Nat.pow_le_pow_left prod _
    _ = _ := by ring

theorem large_source_counterexample (t : ℕ) (ht : 2 ≤ t) :
    let n := t^3
    let p := t^3
    let s := t^2
    Domain n p s ∧ s ≤ p ∧ n < s^3 ∧ n < p*s ∧ n^4*s^6 < p^9 := by
  have u : 0 < t := by omega
  have v := Nat.pow_le_pow_right u (by decide : 2 ≤ 3)
  dsimp only
  refine ⟨⟨ht.trans (Nat.le_self_pow (by decide) _),by positivity,by positivity,v,
      Nat.le_mul_of_pos_left _ (by positivity)⟩,v,?_,?_,?_⟩
  · rw [← pow_mul];exact Nat.pow_lt_pow_right ht (by decide)
  · rw [← pow_add];exact Nat.pow_lt_pow_right ht (by decide)
  · rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_lt_pow_right ht (by decide)

theorem lift (d : Domain n p s) {u m : ℕ} (us : u ≤ s)
    (z : Parabola.Lower n p u m) : m ≤ extremal n p s := by
  apply le_trans (b := RP (Fin n) p u)
  · apply lower_rp
    · simpa using (show 0 < n from lt_of_lt_of_le (by decide) d.order)
    · simpa using z
  · apply rp_mono le_rfl us
    · simpa using d.size
    · simpa using d.cap

theorem lower (d : Domain n p s) (prod : n*k^5 ≤ p*s) (wide : n^2*k^6 ≤ p^3) :
    n*k ≤ 360*extremal n p s := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) d.order
  have hp := d.demands
  by_cases dense : n*k ≤ 2*p
  · obtain ⟨m,z,b⟩ := Parabola.dense d.order d.size d.cap
    have a := lift d le_rfl z
    omega
  have hk : 0 < k := by by_contra! t;rw [Nat.eq_zero_of_le_zero t,mul_zero] at dense;omega
  have big : 2*p ≤ n*k^5 := le_trans (le_of_not_ge dense) (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  let u := n*k^5/p
  have u1 : 1 ≤ u := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have ut : u*p ≤ n*k^5 := Nat.div_mul_le_self _ _
  have us : u ≤ s := Nat.le_of_mul_le_mul_right ((ut.trans prod).trans (mul_comm _ _).le) hp
  have many : n*k^5 ≤ 2*u*p := Parabola.half_div (by omega) hp
  have cap : p ≤ u*n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by positivity)
    calc
      _ ≤ (2*p)^2 := by nlinarith
      _ ≤ (n*k)^2 := Nat.pow_le_pow_left (le_of_not_ge dense) _
      _ = n*k^2*n := by ring
      _ ≤ n*k^5*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide)))
      _ ≤ 2*u*p*n := Nat.mul_le_mul_right _ many
      _ = _ := by ring
  have range : n^4*u^6 ≤ p^9 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^6 by positivity)
    calc
      _ = n^4*(u*p)^6 := by ring
      _ ≤ n^4*(n*k^5)^6 := by gcongr
      _ = (n^2*k^6)^5 := by ring
      _ ≤ (p^3)^5 := Nat.pow_le_pow_left wide _
      _ = _ := by ring
  obtain ⟨m,z,b⟩ := Parabola.theorem_six d.order hp u1 (us.trans d.size) cap range
  have a := lift d us z
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ = n^4*(n*k^5) := by ring
    _ ≤ n^4*(2*u*p) := Nat.mul_le_mul_left _ many
    _ = 2*(n^4*p*u) := by ring
    _ ≤ 2*(180*m)^5 := Nat.mul_le_mul_left _ b
    _ ≤ 2^5*(180*extremal n p s)^5 := by gcongr;decide
    _ = _ := by ring

/-- Right at the caption's boundary the distinction between the two
asymptotic lower comparisons matters. -/
theorem boundary (t : ℕ) (ht : 2 ≤ t) :
    let n := t^3
    let p := t^2
    let s := t^2
    Domain n p s ∧ s ≤ p ∧ p^3 = n^2 ∧ p*s = t*n ∧ p^9 < n^4*s^6 := by
  have u : 0 < t := by omega
  dsimp only
  refine ⟨⟨ht.trans (Nat.le_self_pow (by decide) _),by positivity,by positivity,
      Nat.pow_le_pow_right u (by decide), Nat.le_mul_of_pos_right _ (by positivity)⟩,
    le_rfl,by ring,by ring,?_⟩
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right ht (by decide)

/-- This is an inequality about the right scale of the printed estimate,
not an upper bound on the number of edges forced by a graph. -/
theorem pairwise_scale {d : ℕ} (h : 1 ≤ d) (hn : 0 < n) (small : p^3 ≤ n^2) :
    n^(2*d)*p^((d-1)*(d+1)) ≤ n^(d*(d+1)) := by
  have ex : 2*d*3+2*((d-1)*(d+1)) ≤ d*(d+1)*3 := by
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.succ_sub_one]
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) d]
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm ((d-1)*(d+1)) 3,← pow_mul n (d*(d+1)),pow_mul p]
  apply le_trans (b := n^(2*d*3)*(n^2)^((d-1)*(d+1)))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hn ex

theorem smaller_scales {a b d : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (small : p^3 ≤ n^2) (u : a ≤ n) (v : b ≤ p) :
    a^(2*d)*b^((d-1)*(d+1)) ≤ n^(d*(d+1)) ∧
    (a^4*s^6 ≤ b^9 → a^4*b*s ≤ n^5) := by
  refine ⟨le_trans (by gcongr) (pairwise_scale hd hn small),fun r => ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  calc
    _ = a^20*b^6*(a^4*s^6) := by ring
    _ ≤ a^20*b^6*b^9 := Nat.mul_le_mul_left _ r
    _ = a^20*(b^3)^5 := by ring
    _ ≤ n^20*(n^2)^5 := Nat.mul_le_mul (Nat.pow_le_pow_left u _)
        (Nat.pow_le_pow_left ((Nat.pow_le_pow_left v _).trans small) _)
    _ = _ := by ring

def Eventually (P : ℕ → Prop) : Prop := ∃ j, ∀ i, j ≤ i → P i
def Linear (f : ℕ → ℕ) : Prop := ∃ c, Eventually fun i => f i ≤ c*i
def Outgrows (f g : ℕ → ℕ) : Prop := ∀ c, Eventually fun i => c*g i < f i

variable {P S : ℕ → ℕ}
def Product (P S : ℕ → ℕ) := fun i => P i*S i
noncomputable def Cost (P S : ℕ → ℕ) := fun i => extremal i (P i) (S i)

theorem Eventually.both {A B : ℕ → Prop} (a : Eventually A) (b : Eventually B) :
    Eventually fun i => A i ∧ B i := by
  obtain ⟨j,u⟩ := a
  obtain ⟨k,v⟩ := b
  exact ⟨max j k,fun i h => ⟨u i ((le_max_left _ _).trans h),v i ((le_max_right _ _).trans h)⟩⟩

def Scope (P S : ℕ → ℕ) : Prop :=
  Eventually (fun i => Domain i (P i) (S i)) ∧
  (Eventually (fun i => (S i)^3 ≤ i) ∨ Outgrows (fun i => (P i)^3) (fun i => i^2))

theorem thresholds (a : Scope P S) (c : ℕ) :
    Eventually fun i => Product P S i ≤ (360*c+1)^5*i ∨ c*i < Cost P S i := by
  let k := 360*c+1
  have t : Eventually fun i => Domain i (P i) (S i) ∧
      ((S i)^3 ≤ i ∨ i^2*k^6 ≤ (P i)^3) := by
    rcases a.2 with small|wide
    · obtain ⟨j,h⟩ := a.1.both small
      exact ⟨j,fun i m => ⟨(h i m).1,Or.inl (h i m).2⟩⟩
    · obtain ⟨j,h⟩ := a.1.both (wide (k^6))
      refine ⟨j,fun i m => ⟨(h i m).1,Or.inr ?_⟩⟩
      rw [mul_comm];exact (h i m).2.le
  obtain ⟨j,h⟩ := t
  refine ⟨j,fun i m => ?_⟩
  obtain ⟨d,w⟩ := h i m
  by_cases big : i*k^5 ≤ P i*S i
  · right
    have wide : i^2*k^6 ≤ (P i)^3 := by
      rcases w with small|wide
      · have base : i ≤ P i*S i := (Nat.le_mul_of_pos_right i
          (show 0 < k^5 by unfold k;positivity)).trans big
        exact Parabola.dimensions (small_source small base d.sources) big
      · exact wide
    have b := lower d big wide
    rw [show i*k = 360*(c*i)+i by unfold k;ring] at b
    have pos := d.order
    unfold Cost
    omega
  · left
    unfold Product
    rw [mul_comm ((360*c+1)^5)]
    exact le_of_not_ge big

theorem linear_iff (a : Scope P S) : Linear (Cost P S) ↔ Linear (Product P S) := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨j,t⟩ := (thresholds a c).both h
    exact ⟨(360*c+1)^5,j,fun i m => (t i m).1.resolve_right (not_lt_of_ge (t i m).2)⟩
  · rintro ⟨c,j,h⟩
    exact ⟨3+c,j,fun i m => linear (h i m)⟩

theorem superlinear (a : Scope P S) (big : Outgrows (Product P S) id) :
    Outgrows (Cost P S) id := by
  intro c
  obtain ⟨j,h⟩ := (thresholds a c).both (big ((360*c+1)^5))
  exact ⟨j,fun i m => (h i m).1.resolve_left (not_le_of_gt (h i m).2)⟩

theorem superlinear_iff (a : Scope P S) :
    Outgrows (Cost P S) id ↔ Outgrows (Product P S) id := by
  refine ⟨?_, superlinear a⟩
  intro high c
  obtain ⟨j,t⟩ := high (3+c)
  refine ⟨j,fun i m => lt_of_not_ge fun low => ?_⟩
  exact (not_le_of_gt (t i m)) (linear low)

end ReachabilityPreservers.Regime
