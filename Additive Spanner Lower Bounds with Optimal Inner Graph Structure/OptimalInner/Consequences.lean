import OptimalInner.Rigidity
import OptimalInner.Convexity
import OptimalInner.FiniteMetrics
import OptimalInner.RealBudget

/-! Claim 6.5 and the exact normalization in Claims 7.7, 7.8 and 7.13.
All identities hold for any positive normalization, including the norm
of the supporting direction. -/
namespace OptimalInner.Stripe
open Geometry

def scalarLetters (c h : ℤ) := {u : ℝ | ∃ w ∈ letters c h, (w:ℝ) = u}

theorem scalar_range {c h : ℤ} (hc : 0 < c) (hh : 0 < h) :
    scalarLetters c h ⊆ Set.Icc ((radius c h:ℝ)/2) (radius c h:ℝ) := by
  rintro u ⟨w,hw,rfl⟩
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨row,col⟩ := Finset.mem_product.mp mem
  obtain ⟨lo,hi⟩ := range_ok hc hh row col
  refine ⟨(div_le_iff₀ (by norm_num)).mpr ?_,by exact_mod_cast hi⟩
  rw [mul_comm]
  exact_mod_cast lo

theorem claim_6_5 {c h : ℤ} (hc : 0 < c) (hh : 0 < h)
    {z : ℤ × ℤ} (hz : z ∈ labels c h) :
    X z.1 + Y z.2 ∈
      (convexHull ℝ (signed (scalarLetters c h) (scalarLetters c h))).extremePoints ℝ := by
  obtain ⟨hx,hy⟩ := alpha c h _ hz
  have positive : 0 < radius c h := by have := radius_pos hc hh; omega
  exact lemma_4_3 (by exact_mod_cast positive : (0:ℝ) < radius c h)
    (scalar_range hc hh) (scalar_range hc hh)
    ⟨z.1,⟨z.1,hx,rfl⟩,z.2,⟨z.2,hy,rfl⟩,rfl⟩

end OptimalInner.Stripe

namespace OptimalInner.Move
noncomputable section
variable {r c x y ψ L q k S : ℝ}

def unit (k ψ L S q : ℝ) := (k*(ψ+L))/(S/q)

theorem claim_7_13 (hp : Params r c x y ψ L) (hq : 0 < q)
    (hk : 0 < k) (balanced : 2*S = k*D x y) :
    0 < S/q ∧ unit k ψ L S q = 2*(ψ+L)*q / D x y := by
  have hd := (den hp).1
  have pos : 0 < S := by linarith only [balanced,mul_pos hk hd]
  refine ⟨div_pos pos hq,?_⟩
  unfold unit
  apply (div_eq_div_iff (div_pos pos hq).ne' hd.ne').mpr
  calc
    _ = (ψ+L)*(k*D x y) := by ring
    _ = 2*(ψ+L)*S := by rw [← balanced]; ring
    _ = _ := by rw [mul_assoc (2*(ψ+L)),mul_div_cancel₀ _ hq.ne']

theorem normalize_excess (hp : Params r c x y ψ L) (hq : 0 < q)
    (hk : 0 < k) (balanced : 2*S = k*D x y) (length s : ℝ) :
    D x y*(length-unit k ψ L S q*(s/q)) = excess x y ψ L length s := by
  have eq := (claim_7_13 hp hq hk balanced).2
  rw [mul_sub,← mul_assoc (D x y),eq,mul_div_cancel₀ _ (den hp).1.ne',
    mul_assoc (2*(ψ+L)),mul_div_cancel₀ _ hq.ne']
  rfl

theorem claim_7_7 (hp : Params r c x y ψ L) (hq : 0 < q) (hk : 0 < k)
    (pos len : ℕ → ℝ) (n : ℕ) (balanced : 2*(pos n-pos 0) = k*D x y) :
    (∑ i ∈ Finset.range n,
      (len i-unit k ψ L (pos n-pos 0) q*((pos (i+1)-pos i)/q))) =
      (∑ i ∈ Finset.range n, len i)-k*(ψ+L) := by
  apply mul_left_cancel₀ (den hp).1.ne'
  rw [Finset.mul_sum]
  simp_rw [normalize_excess hp hq hk balanced,excess]
  rw [telescope]
  have eq := congrArg (fun z : ℝ => (ψ+L)*z) balanced
  linarith only [eq]

end
end OptimalInner.Move

/-! Claims 7.17 and 7.18, and Lemma 7.19, for the whole-pipe decomposition.
The measured length includes the terminal inner segment. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe Move

variable {m ν f d ψ k b l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {g : Good m ν f d ψ a r c h} {p : Label} {s : Saved m ν}

def Changed (t : SectionsOf A g s p k b l n) :=
  ¬(b = k ∧ ∀ i ≤ b, (t.enter i).1 = atV p (i+1))

theorem changed_long (hd : p ∈ family a r (labels c h)) (t : SectionsOf A g s p k b l n)
    (h : Changed A t) : k < b := by
  by_contra! bound
  apply h
  obtain ⟨w,start,stop⟩ := (over A a r d g.pipe).projected
    (fun _ _ e => (pruned_info A g.rp g.large g.dirs e.1).1) t
  have hw : Walk r (fun i => (t.enter i).1) b := by
    intro i hi
    rcases w i hi with ⟨z,he,e⟩|⟨z,he,e⟩
    · exact ⟨z,(arc_info g.rp g.large g.dirs he).2.2,Or.inl e⟩
    · exact ⟨z,(arc_info g.rp g.large g.dirs he).2.2,Or.inr e⟩
  change (t.enter 0).1 = atV p 1 at start
  change (t.enter b).1 = atV p (k+1) at stop
  rw [track_shift p k] at stop
  obtain ⟨hx,hy⟩ := g.dirs _ (family_iff.mp hd).1.2
  obtain ⟨eq,path⟩ := unique_shortest g.rp hx hy hw start stop bound
  exact ⟨eq,fun i hi => (path i (hi.trans bound)).trans (track_shift p i).symm⟩

theorem claim_7_18 (hd : p ∈ family a r (labels c h))
    (t : SectionsOf A g s p k b l n) (ok : ∀ i ≤ b, ready A d p (t.enter i))
    (diff : Changed A t) :
    k*(Attach.length m ν f d+ψ)+ψ ≤ n := by
  by_contra! fail
  have short : n ≤ k*(Attach.length m ν f d+ψ)+(ψ-1) := by omega
  have le := crossings_bound A t ok (by have := g.pipe; omega : ψ-1 < ψ) short
  exact (changed_long A hd t diff).not_ge le

theorem claim_7_17 (hd : p ∈ family a r (labels c h))
    (t : SectionsOf A g s p k b l n)
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u)
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ)
    (bad : ¬∀ i ≤ b, ready A d p (t.enter i)) :
    (ψ:ℤ) ≤ 32*c^2*((n:ℤ)-k*(Attach.length m ν f d+ψ)) := by
  let base := k*(Attach.length m ν f d+ψ)
  have hp := parameters g hc hd small
  have len : base < n := by
    by_contra! fail
    exact bad (all_ready A hd t hp hc hk (δ := 0) (by simpa using g.pipe) (by simpa using fail))
  by_contra! fail
  have gap : 32*c^2*((n-base:ℕ):ℤ) < ψ := by
    rw [Nat.cast_sub len.le]
    unfold base
    push_cast
    exact fail
  exact bad (all_ready A hd t hp hc hk gap (by change n ≤ base+(n-base); omega))

theorem lemma_7_19 (hd : p ∈ family a r (labels c h)) (t : SectionsOf A g s p k b l n)
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u)
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ) (diff : Changed A t) :
    (ψ:ℤ) ≤ 32*c^2*((n:ℤ)-k*(Attach.length m ν f d+ψ)) := by
  by_cases ok : ∀ i ≤ b, ready A d p (t.enter i)
  · have length : (k:ℤ)*(Attach.length m ν f d+ψ)+(ψ:ℤ) ≤ n := by
      exact_mod_cast claim_7_18 A hd t ok diff
    have factor : 1 ≤ 32*c^2 := by nlinarith
    have nonneg : 0 ≤ (n:ℤ)-k*(Attach.length m ν f d+ψ) := by omega
    exact (show (ψ:ℤ) ≤ (n:ℤ)-k*(Attach.length m ν f d+ψ) by omega).trans
      (le_mul_of_one_le_left nonneg factor)
  · exact claim_7_17 A hd t hc hk small ok

end OptimalInner.Obstacle

/-! The integer slack obstruction implies the full minimum bound even
for fractional errors and a pipe of length one. -/
namespace OptimalInner.Weighted
open Pipe
noncomputable section
variable {V E : Type} [DecidableEq E] (H : Weighted V E) (w : E → ℕ)

def integral : Weighted V E where
  left := H.left
  right := H.right
  cost e := w e

theorem integral_lower {G : Graph V}
    (walk : ∀ e, Travel G.adj (H.left e) (H.right e) (w e)) :
    (integral H w).Noncontracting G.adj := by
  intro x y z s r
  induction r with
  | nil x => exact ⟨0,by simp,Travel.stay _ _⟩
  | forward e _ ih =>
    obtain ⟨n,le,t⟩ := ih
    exact ⟨w e+n,by simp only [integral,Nat.cast_add]; linarith only [le],
      Travel.join (walk e) t⟩
  | backward e _ ih =>
    obtain ⟨n,le,t⟩ := ih
    exact ⟨w e+n,by simp only [integral,Nat.cast_add]; linarith only [le],
      Travel.join (Travel.reverse G.symm (walk e)) t⟩

theorem integral_route (cheap : ∀ e, (w e:ℝ) ≤ H.cost e)
    {x y : V} {z : ℝ} {s : Finset E} (r : H.Route x y z s) :
    ∃ n : ℕ, (n:ℝ) ≤ z ∧ (integral H w).Route x y n s := by
  induction r with
  | nil x => exact ⟨0,by simp,by rw [Nat.cast_zero]; exact .nil _⟩
  | forward e _ ih =>
    obtain ⟨n,le,t⟩ := ih
    exact ⟨w e+n,by rw [Nat.cast_add]; exact add_le_add (cheap e) le,
      by rw [Nat.cast_add]; exact .forward e t⟩
  | backward e _ ih =>
    obtain ⟨n,le,t⟩ := ih
    exact ⟨w e+n,by rw [Nat.cast_add]; exact add_le_add (cheap e) le,
      by rw [Nat.cast_add]; exact .backward e t⟩

theorem normalize {G : Graph V} {ε : ℝ} {δ : ℕ} (lower : H.Noncontracting G.adj)
    (upper : H.Upper G.adj ε) (lt : ε < (δ:ℝ)+1) :
    ∃ H' : Weighted V E, H'.Noncontracting G.adj ∧ H'.Upper G.adj δ := by
  let weights (e : E) := Classical.choose (edge_bound lower e)
  have cost (e : E) : (weights e:ℝ) ≤ H.cost e := (Classical.choose_spec (edge_bound lower e)).1
  have walk (e : E) : Travel G.adj (H.left e) (H.right e) (weights e) :=
    (Classical.choose_spec (edge_bound lower e)).2
  refine ⟨integral H weights,integral_lower H weights walk,?_⟩
  intro x y d path
  obtain ⟨z,s,r,b⟩ := upper _ _ _ path
  obtain ⟨n,le,t⟩ := integral_route H weights cost r
  have small : n < d+δ+1 := by
    have h : (n:ℝ) < d+(δ:ℝ)+1 := by linarith only [le,b,lt]
    exact_mod_cast h
  exact ⟨n,s,t,by exact_mod_cast (show n ≤ d+δ by omega)⟩

end
end OptimalInner.Weighted

namespace OptimalInner.Clique
open Outer Pipe
variable {a r : ℤ} {ψ : ℕ} {E : Type} [DecidableEq E] [Fintype E]

theorem real_threshold (hp : 0 < ψ) (hr : 4 ≤ r) (ha : 8*r ≤ a)
    (H : Weighted (Point End) E) (few : 32*Fintype.card E < (family a r (dirs r)).card)
    (lower : H.Noncontracting (Adj a r hp)) {ε : ℝ} (upper : H.Upper (Adj a r hp) ε) :
    min (ψ:ℝ) ((a:ℝ)/(32*r)) ≤ ε := by
  classical
  by_contra! fail
  obtain ⟨hψ,ha'⟩ := lt_min_iff.mp fail
  have ex : ∃ n : ℕ, ε < (n:ℝ)+1 := by
    obtain ⟨u,hu⟩ := exists_nat_gt ε
    exact ⟨u,by linarith⟩
  let δ := Nat.find ex
  have less : ε < (δ:ℝ)+1 := Nat.find_spec ex
  have bound : δ < ψ ∧ 32*r*δ ≤ a := by
    by_cases hz : δ = 0
    · rw [hz,Nat.cast_zero,mul_zero]
      exact ⟨hp,by omega⟩
    have h : ¬ ε < ((δ-1:ℕ):ℝ)+1 := Nat.find_min ex (show δ-1 < δ by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ δ),Nat.cast_one,sub_add_cancel] at h
    have val := le_of_not_gt h
    have rp : 0 < 32*(r:ℝ) := by exact_mod_cast (show 0 < 32*r by omega)
    have aux := (lt_div_iff₀ rp).mp (val.trans_lt ha')
    rw [mul_comm] at aux
    exact ⟨by exact_mod_cast val.trans_lt hψ,by exact_mod_cast aux.le⟩
  let G := graph (by omega : 0 < r) (by omega : 8*r ≤ a) hp
  obtain ⟨H',lo,up⟩ := Weighted.normalize H (G := G) lower upper less
  exact lemma_5_4 hp hr ha bound.2 bound.1 H' few lo up

end OptimalInner.Clique
