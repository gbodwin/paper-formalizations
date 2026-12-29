import History.Floors
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}
variable {d : ℕ} {z l t : ℝ}

def frameSize (d L r : ℕ) := L^(d-1) * r^(d*(d+1))
def directions (d r : ℕ) := r^(d*(d-1))
def density (d : ℕ) (t : ℝ) := (d:ℝ)*(d-1)/(d+1)*t
def border (d : ℕ) (l t : ℝ) := ((d:ℝ)-1)*l + d*t

/-- Quantitative input from CE, SODA 2005 extended abstract, §3.
Both integer parameters range independently above a dimension-dependent
cutoff. The journal edition is not presumed identical. -/
def CE (d : ℕ) : Prop :=
  ∃ c cut : ℕ, 0 < c ∧ 0 < cut ∧ ∀ L r : ℕ, cut ≤ L → cut ≤ r →
    Frame L (frameSize d L r) (directions d r) c

lemma sizes {K L r N : ℕ} (hd : 3 ≤ d) (hn : 0 < N) (hk : 0 < k) (hK : 0 < K)
    (hL : Fit K (2*K) L ((N:ℝ)^l)) (hr : Fit K (2*K) r ((N:ℝ)^(t/(d+1)))) :
    Fit K (directions d (2*K)) (directions d r) ((N:ℝ)^density d t) ∧
    Fit K ((frameSize d (2*K) (2*K))^k) ((frameSize d L r)^k)
      ((N:ℝ)^((k:ℝ)*border d l t)) := by
  have hp : 0 < (N:ℝ) := by positivity
  have dp : 1 ≤ d := by omega
  have dp' : 0 < d := by omega
  constructor
  · have h := hr.pow hK (show 0 < d*(d-1) from Nat.mul_pos dp' (by omega))
    rw [← Real.rpow_mul_natCast hp.le] at h
    have e : t/(d+1) * ((d*(d-1) : ℕ) : ℝ) = density d t := by
      unfold density; rw [Nat.cast_mul,Nat.cast_sub dp,Nat.cast_one]; ring
    rw [e] at h
    exact h
  · have h := ((hL.pow hK (show 0 < d-1 by omega)).mul
      (hr.pow hK (show 0 < d*(d+1) by positivity)) hK).pow hK hk
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le] at h
    have e : (l*((d-1:ℕ):ℝ)+t/(d+1)*((d*(d+1):ℕ):ℝ))*k = (k:ℝ)*border d l t := by
      unfold border
      rw [Nat.cast_mul,Nat.cast_sub dp,Nat.cast_one,Nat.cast_add,Nat.cast_one]
      field_simp
    rw [e] at h
    exact h

theorem exact_pair (hd : 3 ≤ d) (hk : 0 < k) (raw : CE d)
    (rates : Rates k z d l t) :
    ∃ R N₀ : ℕ, 0 < R ∧ ∀ N P : ℕ, N₀ ≤ N → 1 ≤ P → P ≤ N^2 →
      (N:ℝ)^(1+z/k) ≤ (P:ℝ) →
      ∃ (G : SimpleGraph (Fin N)) (Q : Finset (Fin N × Fin N)), Q.card = P ∧
        ∀ H, Spans G H Q (2*k-1) →
          (N:ℝ)^(1+density d t) ≤ (R:ℝ)*H.edgeFinset.card := by
  obtain ⟨c,cut,hc,hd',raw'⟩ := raw
  obtain ⟨hl,ht,eN,eP,_⟩ := rates
  let K := nloss k c + ploss k c + 1
  have kp : 0 < K := Nat.succ_pos _
  obtain ⟨n₁,a⟩ := fit_floor hl kp hd'
  obtain ⟨n₂,b⟩ := fit_floor (show 0 < t/((d:ℝ)+1) by positivity) kp hd'
  let R := 2*K * frameSize d (2*K) (2*K)^k * directions d (2*K)
  refine ⟨R*eloss k c,n₁+n₂+1,by unfold R eloss frameSize directions; positivity,?_⟩
  intro N P hn lo hi cap
  have np : 0 < N := by omega
  have nr : 0 < (N:ℝ) := by positivity
  obtain ⟨L,lbig,hL⟩ := a N (by omega)
  obtain ⟨r,rbig,hr⟩ := b N (by omega)
  obtain ⟨D,F⟩ := sizes hd np hk kp hL hr
  have n := hL.mul F kp
  have p := D.mul F kp
  change l+(k:ℝ)*border d l t = 1 at eN
  change density d t+(k:ℝ)*border d l t = 1+z/k at eP
  rw [← Real.rpow_add nr,eN,Real.rpow_one] at n
  rw [← Real.rpow_add nr,eP] at p
  obtain ⟨G,Q,q,h⟩ := pairwise hk (raw' L r lbig rbig)
    (N := N) (P := P)
    ((Nat.mul_le_mul_right _ (show nloss k c ≤ K by unfold K; omega)).trans (by exact_mod_cast n.lo))
    ((Nat.mul_le_mul_right _ (show ploss k c ≤ K by unfold K; omega)).trans (by exact_mod_cast p.lo.trans cap))
    lo hi
  refine ⟨G,Q,q,?_⟩
  intro H hH
  rw [Real.rpow_add nr,Real.rpow_one]
  apply (n.mul D kp).hi.trans
  norm_cast
  apply le_trans _ (Nat.mul_le_mul_left R (h H hH) |>.trans_eq (mul_assoc ..).symm)
  unfold R
  exact le_of_eq (by ring)

/-- Every normalized exponent z in [0,1) gives a strict pairwise
improvement. The quantitative CE inputs used here are explicit. -/
theorem pairwise_interval (hk : 0 < k) (lo : 0 ≤ z) (hi : z < 1)
    (input : ∀ d : ℕ, 3 ≤ d → CE d) :
    ∃ (d : ℕ) (l t : ℝ), 3 ≤ d ∧ Rates k z d l t ∧
    ∃ R N₀ : ℕ, 0 < R ∧ ∀ N P : ℕ, N₀ ≤ N → 1 ≤ P → P ≤ N^2 →
      (N:ℝ)^(1+z/k) ≤ (P:ℝ) →
      ∃ (G : SimpleGraph (Fin N)) (Q : Finset (Fin N × Fin N)), Q.card = P ∧
        ∀ H, Spans G H Q (2*k-1) →
          (N:ℝ)^(1+density d t) ≤ (R:ℝ)*H.edgeFinset.card := by
  obtain ⟨d,hd,l,t,h⟩ := dimensions (show 1 ≤ (k:ℝ) by exact_mod_cast hk) lo hi
  exact ⟨d,l,t,hd,h,exact_pair hd hk (input d hd) h⟩
end
end History
