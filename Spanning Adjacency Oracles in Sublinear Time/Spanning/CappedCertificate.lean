import Spanning.CodedCert

namespace Spanning.CertRead
open Memory Bounds Sampling Sampling.Machine State Finset Scales

/-- Theorems 1.3 and 2.7, with the initial scan retained for arbitrarily large ε. -/
theorem capped_certificate {f : ℕ → ℕ} (h : Poly f) (positive : ∀ n, 1 ≤ f n) :
    Poly (multiplier f) ∧ Poly (fun n => queryBound f n+1) ∧
    ∃ N, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ ε : ℝ, 0 < ε →
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ B ≤ (2^Nat.clog 2 n)^7 ∧
    let q := Total.loadParams n A B
    let L := q.val.1.val
    let R := q.val.2.val
    let t := f n*cap n L R (L*99) (f n)+4
    let T := BlockTape L (t/coinCost L)
    L = Nat.clog 2 n ∧ R ≤ L*(n+1) ∧
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:ℝ) ≤ 2*(multiplier f n:ℝ)*(n*max 1 (1/ε)) ∧
    ∀ I : Input n,
      (∀ z : T, q.steps+(prepare I hn R (f n) z).steps ≤ Total.startup n+(t+2) ∧
        reliable I (f n) (prepare I hn R (f n) z).val) ∧
      1-1/(n:ℝ)^81 ≤ chance (fun z : T =>
        ((robust I (prepare I hn R (f n) z).val).card:ℝ) ≤ f n*((1+ε)*n)) := by
  obtain ⟨a,b,N,g⟩ := coded_certificate h positive
  refine ⟨a,b,N,fun n hn => ?_⟩
  obtain ⟨hn,w⟩ := g n hn
  refine ⟨hn,fun ε ep => ?_⟩
  let δ := min ε (1/2)
  have dp : 0 < δ := lt_min ep (by norm_num)
  have ds : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨A,B,i,j,l,L,R,count,cost,time,all⟩ := w δ dp ds
  refine ⟨A,B,i,j,l,L,R,count,cost,time.trans ?_,fun I => ⟨(all I).1,(all I).2.trans ?_⟩⟩
  · have inv : 1/δ ≤ 2*max 1 (1/ε) := by
      rcases le_total ε (1/2) with le|le
      · rw [show δ = ε from min_eq_left le]
        linarith [le_max_right (1:ℝ) (1/ε),le_max_left (1:ℝ) (1/ε)]
      · rw [show δ = 1/2 from min_eq_right le]
        linarith [le_max_left (1:ℝ) (1/ε)]
    apply le_trans _ (show (n:ℝ)*multiplier f n*(2*max 1 (1/ε)) =
      2*multiplier f n*(n*max 1 (1/ε)) by ring).le
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left inv (by positivity)
  · apply chance_mono
    intro z hz
    exact hz.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add_right (show δ ≤ ε from min_le_left ..) _)
        (by positivity)) (by positivity))

end Spanning.CertRead
