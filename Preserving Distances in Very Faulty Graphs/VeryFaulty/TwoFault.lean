import VeryFaulty.Chunks
import VeryFaulty.Families
set_option exponentiation.threshold 50000
namespace VeryFaulty.Unit
namespace Bundle
open Matching

def space (v r c u g : ℕ) := u+u+c*v+2*(c*r)*g+overhead u 1 g+overhead u 1 g

theorem pack {V R : Type} [Fintype V] [Fintype R] {E : Edges V} {x y : R → V}
    {l g k β m D n : ℕ} (rich : Rich E x y l g k) (r : R) (hg : β < g)
    (hm : 0 < m) (size : (D*m^2+1)*Fintype.card R < m^D)
    (bound : space (Fintype.card V) (Fintype.card R) (m^D) ((2*m)^D) g ≤ n) :
    ∃ A : Block, Fintype.card A.V = n ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 β → m^D*k ≤ H.card := by
  classical
  obtain ⟨M⟩ := Matching.build R size
  have hu : 0 < (2*m)^D := Nat.pow_pos (by omega)
  have cu : Fintype.card (Box D (2*m)) ≤ (2*m)^D := by simp [Box]
  obtain ⟨B,_,le,cl,dis,hard⟩ := theorem35_transfer (inner M E x y rich r (by omega)) hg _ _ hu hu cu cu
  have fit : Fintype.card B.V ≤ n := by
    apply le.trans
    simpa only [N,Corridor.Node,Place,Link,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,Box,Fintype.card_fun,space] using bound
  let a := n - Fintype.card B.V
  refine ⟨pad B a,?_,clean_join cl (fun _ _ h => (Finset.notMem_empty _ h).elim),
    fun e => dis (Sum.inl.inj e),?_⟩
  · change Fintype.card (B.V ⊕ Fin a) = n
    rw [Fintype.card_sum,Fintype.card_fin]; unfold a; omega
  intro H h
  have u := (hard _ (restrict_pad B a h)).trans
    (restrict_card (f := Unit.left (Fin a)) Sum.inl_injective)
  rw [show Fintype.card (Box D m) = m^D by simp [Box]] at u; exact u

open Tracks
theorem fits {t v r : ℕ} (ht : 2^15364+3000000 ≤ t)
    (hv : v ≤ (t^16)^800) (hr : r = 144*(t^16)^960) :
    space v r (t^15364) ((2*t)^15364) (t^2) ≤ t^30733 := by
  have hp : 0 < t := by omega
  have hu : 0 < (2*t)^15364 := Nat.pow_pos (by omega)
  have ub : (2*t)^15364 ≤ t^15365 := by
    rw [mul_pow]; exact (Nat.mul_le_mul_right (t^15364) (by omega : 2^15364 ≤ t)).trans (by rw [← pow_succ'])
  have hp' (i : ℕ) (hi : i ≤ 30732) : t^i ≤ t^30732 := Nat.pow_le_pow_right hp hi
  have ov := (overhead_one hu (t^2)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub _))
  unfold space
  subst r
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add ub ub) (Nat.mul_le_mul_left _ hv)) le_rfl) ov) ov).trans
  calc
    _ = 2*t^15365+t^28164+288*t^30726+18*t^30732+54*t^30730 := by ring
    _ ≤ 363*t^30732 := by
      have := hp' 15365 (by decide); have := hp' 28164 (by decide)
      have := hp' 30726 (by decide); have := hp' 30730 (by decide)
      omega
    _ ≤ t*t^30732 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem sphere {t : ℕ} (ht : 2^15364+3000000 ≤ t) :
    (15364*t^2+1)*(144*(t^16)^960) < t^15364 := by
  have hp : 0 < t := by omega
  have hle : t^15360 ≤ t^15362 := Nat.pow_le_pow_right hp (by decide)
  calc
    _ = 2212416*t^15362+144*t^15360 := by ring
    _ ≤ 2212560*t^15362 := by omega
    _ < t^2*t^15362 := Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by omega : 2212560 < t) (Nat.le_pow (by decide))) (Nat.pow_pos hp)
    _ = _ := by ring


theorem concrete {t n : ℕ} (ht : 2^15364+3000000 ≤ t) (lo : t^30733 ≤ n) :
    ∃ A : Block, Fintype.card A.V = n ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 t → t^30738 ≤ H.card := by
  have hp : 0 < t := by omega
  have hh : 100000 ≤ t^16 := (by omega : 100000 ≤ t).trans (Nat.le_pow (by decide))
  let c₀ : C₀ (t^16) := ⟨0,Nat.pow_pos (Nat.pow_pos hp)⟩
  have rich := Tracks.rich (Parabola.tracks 12 ((t^16)^16) (t^16)) c₀
    (Nat.pow_pos hp) (by ring_nf; exact le_rfl : t^14*t^2 ≤ t^16)
  have count := bits (t^16)
  have large : 0 < Fintype.card (R₀ (t^16)) := by
    rw [count]; exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos hp))
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp large
  have sel : (15364*t^2+1)*Fintype.card (R₀ (t^16)) < t^15364 := by
    rw [count]; exact sphere ht
  have tol : t < t^2 := by nlinarith
  obtain ⟨A,sz,clean,dis,hard⟩ := pack rich r tol hp sel ((fits ht (Tracks.core hh) count).trans lo)
  refine ⟨A,sz,clean,dis,fun H ok => le_trans ?_ (hard H ok)⟩
  change t^30738 ≤ t^15364 * (Fintype.card (R₀ (t^16)) * t^14)
  rw [count,show t^15364*(144*(t^16)^960*t^14) = 144*t^30738 by ring]
  exact Nat.le_mul_of_pos_left _ (by decide)
end Bundle

theorem powers {a b c d t : ℕ} (ht : 0 < t) (h : a*b ≤ c*d) : (t^a)^b ≤ (t^c)^d := by
  rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right ht h

/-- A two-fault single-pair additive lower bound for all sufficiently large sizes. -/
theorem theorem35 (u n : ℕ) (hu : 2^15364+3000000 ≤ u) (hn : u^30733 ≤ n) :
    ∃ (A : Block) (β : ℕ), Fintype.card A.V = n ∧ n ≤ β^30734 ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} 2 β → n^10001 ≤ H.card^10000 := by
  obtain ⟨t,ht,lo,hi⟩ := OracleFamily.choose_scale (by decide) (by omega) hn
  obtain ⟨A,sz,cl,dis,hard⟩ := Bundle.concrete (hu.trans ht) lo
  refine ⟨A,t,sz,hi,cl,dis,?_⟩
  intro H ok
  apply (Nat.pow_le_pow_left hi 10001).trans
  apply le_trans _ (Nat.pow_le_pow_left (hard H ok) 10000)
  exact powers (by omega) (by decide)
end VeryFaulty.Unit
