import Spanning.KGuardFamily
import Spanning.TotalInteger

namespace Spanning.CertRead
open Memory Memory.Bounds Sampling Sampling.Machine State Finset Scales

open Classical in
theorem robust_integer {f : ℕ → ℕ} (h : Poly f) (positive : ∀ n, 1 ≤ f n) :
    Poly (multiplier f) ∧ Poly (fun n => queryBound f n + 1) ∧
    ∃ N, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ A B : ℕ, 0 < A → A < B → B ≤ (2^Nat.clog 2 n)^7 →
    let ε := (A:ℝ)/B
    let q := Total.loadParams n A B
    let L := q.val.1.val
    let R := q.val.2.val
    let t := f n*cap n L R (L*99) (f n) + 4
    let T := BlockTape L (t/coinCost L)
    L = Nat.clog 2 n ∧ R ≤ L*(n+1) ∧
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:ℝ) ≤ n*(multiplier f n:ℝ)/ε ∧
    ∀ I : Input n,
      (∀ z : T, q.steps+(prepare I hn R (f n) z).steps ≤ Total.startup n+(t+2) ∧
        reliable I (f n) (prepare I hn R (f n) z).val) ∧
      n^81*(univ.filter fun z : T =>
        (f n:ℝ)*((1+ε)*n) < ((robust I (prepare I hn R (f n) z).val).card:ℝ)).card ≤
        2^chargeBits L t := by
  obtain ⟨a,b,N,w⟩ := robust_family h positive
  refine ⟨a,b,N,fun n large => ?_⟩
  obtain ⟨hn,u⟩ := w n large
  refine ⟨hn,fun A B ap ab hb => ?_⟩
  obtain ⟨l,r,time⟩ := Total.input_ok (n := n) rfl ab.le hb
  have bp := ap.trans ab
  have pos : (0:ℝ) < B := by exact_mod_cast bp
  have ep : 0 < (A:ℝ)/B := div_pos (by exact_mod_cast ap) pos
  have es : (A:ℝ)/B < 1 := by rw [div_lt_iff₀ pos,one_mul]; exact_mod_cast ab
  dsimp only [Total.loadParams]
  rw [l,r,Total.rounded_eq ap bp (rfl : (A:ℝ)/B = _) n (Nat.clog 2 n)]
  obtain ⟨count,bits,capTime,g⟩ := u _ ep es
  exact ⟨rfl,counter_limit ep n _,count,bits,capTime,fun I =>
    ⟨fun z => ⟨Nat.add_le_add time ((g I).1 z).1,((g I).1 z).2⟩,(g I).2⟩⟩

end Spanning.CertRead
