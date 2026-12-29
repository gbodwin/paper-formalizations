import Plans18

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Compress
open Learn Oracle
variable {V : Type} [Fintype V] [Nonempty V]

def steps (A : Mat V) (δ : ℝ) (s : ℕ) :=
  1 + ⌈(9:ℝ) / 2 * (total A / δ) * s⌉₊
def weights (A : Mat V) (δ : ℝ) (find : Mat V → Cut V) (s : ℕ) :=
  learned A (2*δ) find (steps A δ s)
def pilot (A : Mat V) (δ : ℝ) (find : Mat V → Cut V) (s : ℕ) :
    V → Label (steps A δ s) := fun v i =>
  let C := chosen A (weights A δ find s) (2*δ) find i.val
  (C.1 v,C.2 v)

theorem weights_pos (G : Graph V) (ht : 0 < total G.adj) (δ : ℝ) (find : Mat V → Cut V) (s : ℕ) :
    ∀ i, 0 < weights G.adj δ find s i :=
  (diag_prop (mu_prob G.adj_nonneg ht) (play_prob (run_nn _ _))).1

theorem pilot_bound (G : Graph V) (ht : 0 < total G.adj) {δ B K : ℝ} (hd : 0 < δ)
    (find : Mat V → Cut V) (hk : 0 ≤ K) (oracle : Guarantee find K)
    {s : ℕ} (hs : 0 < s) (promise : ∃ d, Pseudo G.adj d s B) (he : B ≤ Real.sqrt s * δ) :
    let A := G.adj
    let f := pilot A δ find s
    let e := weights A δ find s
    ∀ C, |rect (A-extend e f (push A f)) C| ≤ 8*K*δ := by
  intro A f e
  obtain ⟨d,h⟩ := promise
  have hb := (mul_nonneg (mass_nn h.1) (norm_nonneg _)).trans h.2
  have hl : 0 < total A / δ := div_pos ht hd
  let r := steps A δ s
  have hr : 0 < r := by unfold r steps; omega
  have room : 18 * (total A / δ) * B^2 ≤ r * (2 * δ)^2 := by
    have i := pow_le_pow_left₀ hb he 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at i
    have j : (9:ℝ)/2 * (total A / δ) * s ≤ r := by
      unfold r steps
      push_cast
      linarith only [Nat.le_ceil ((9:ℝ)/2 * (total A / δ) * s)]
    linarith only [mul_le_mul_of_nonneg_left i (show 0 ≤ 18 * (total A / δ) by positivity),
      mul_le_mul_of_nonneg_right j (sq_nonneg δ)]
  have rel := learned_prop A (2*δ) find r G.adj_nonneg ht (by positivity) hr hs h
    (by linarith only [he]) hl (by have hta : 0 < total A := ht; field_simp; linarith) room hk oracle
  let H := decode e (walk A e (2*δ) find r)
  have hg (p q : V × V) (hp : f p.1 = f q.1) (hq : f p.2 = f q.2) : H p = H q := by
    unfold H
    have pos : ∀ i, 0 < e i := rel.1
    rw [short A e _ _ pos,short A e _ _ pos]
    apply sum_congr rfl
    intro i _
    have h1 := congrArg Prod.fst (congrFun hp i)
    have h2 := congrArg Prod.snd (congrFun hq i)
    let D := chosen A e (2*δ) find i.val
    change D.1 p.1 = D.1 q.1 at h1
    change D.2 p.2 = D.2 q.2 at h2
    unfold D at h1 h2
    rw [inside,inside,h1,h2]
  rw [show 8*K*δ = 2 * (K*(2*(2*δ))) by ring]
  exact smooth A rel.1 f H hg rel.2.2

def options (G : Graph V) (η δ : ℝ) (find : Mat V → Cut V) (s : ℕ)
    (strong : Bool) (n : ℕ) :=
  plans (quotient G (pilot G.adj δ find s)) η strong n

def result (G : Graph V) (ht : 0 < total G.adj) (δ : ℝ) (find : Mat V → Cut V) (s : ℕ)
    {n : ℕ} (p : Plan (Label (steps G.adj δ s)) n) :=
  let f := pilot G.adj δ find s
  lift (weights_pos G ht δ find s) f (build (quotient G f) p)

theorem result_constant (G : Graph V) (ht : 0 < total G.adj) (δ : ℝ)
    (find : Mat V → Cut V) (s : ℕ) {n : ℕ} (p : Plan (Label (steps G.adj δ s)) n) :
    ConstantOn (p.2.2 ∘ pilot G.adj δ find s) (result G ht δ find s p) :=
  lift_constant (weights_pos G ht δ find s) _ (coarse_constant _ _ (guess_pos p.2.1))

theorem weak (G : Graph V) (ht : 0 < total G.adj) {η B K : ℝ} (he : 0 < η)
    (find : Mat V → Cut V) (hk : 0 ≤ K) (oracle : Guarantee find K)
    {k : ℕ} (hp : 0 < k) (promise : ∃ d, Pseudo G.adj d k B) (en : B ≤ Real.sqrt k * η) :
    let F := options G η η find k false k
    F.Nonempty ∧ ∀ p ∈ F, ∀ C, |rect (G.adj - (result G ht η find k p).adj) C| ≤ (8*K+8)*η := by
  intro F
  let f := pilot G.adj η find k
  let e := weights G.adj η find k
  let Q := quotient G f
  obtain ⟨q,Y,hy,h⟩ := proxy f hp promise en
  refine ⟨weak_plans Q hp en q Y (hy k) (by rw [show Q.adj = _ from quotient_adj G f]; exact h),?_⟩
  intro p hP C
  let H := build Q p
  have u : ∀ D, |rect (Q.adj - H.adj) D| ≤ 8*η := (mem_filter.mp hP).2
  obtain ⟨D,hD⟩ := rect_extend (weights_pos G ht η find k) f (Q.adj-H.adj) C
  have v := hD.trans (u D)
  rw [extend_sub,show Q.adj = push G.adj f from quotient_adj G f,← lift_adj (weights_pos G ht η find k),rect_sub] at v
  have w := pilot_bound G ht he find hk oracle hp promise en C
  rw [rect_sub] at w ⊢
  change |rect G.adj C - rect (extend e f (push G.adj f)) C| ≤ _ at w
  change |rect (extend e f (push G.adj f)) C - rect (result G ht η find k p).adj C| ≤ 8*η at v
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp w).1,(abs_le.mp v).1],
    by linarith only [(abs_le.mp w).2,(abs_le.mp v).2]⟩

end GraphRegularity.Compress
