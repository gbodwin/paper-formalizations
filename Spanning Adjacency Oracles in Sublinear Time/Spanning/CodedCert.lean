import Spanning.AccuracyCode
import Spanning.UniformCert

namespace Spanning.CertRead
open Memory Bounds Sampling Sampling.Machine State Finset Scales

theorem coded_certificate {f : ℕ → ℕ} (h : Poly f) (positive : ∀ n, 1 ≤ f n) :
    Poly (multiplier f) ∧ Poly (fun n => queryBound f n+1) ∧
    ∃ N, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ B ≤ (2^Nat.clog 2 n)^7 ∧
    let q := Total.loadParams n A B
    let L := q.val.1.val
    let R := q.val.2.val
    let t := f n*cap n L R (L*99) (f n)+4
    let T := BlockTape L (t/coinCost L)
    L = Nat.clog 2 n ∧ R ≤ L*(n+1) ∧
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:ℝ) ≤ n*(multiplier f n:ℝ)/ε ∧
    ∀ I : Input n,
      (∀ z : T, q.steps+(prepare I hn R (f n) z).steps ≤ Total.startup n+(t+2) ∧
        reliable I (f n) (prepare I hn R (f n) z).val) ∧
      1-1/(n:ℝ)^81 ≤ chance (fun z : T =>
        ((robust I (prepare I hn R (f n) z).val).card:ℝ) ≤ f n*((1+ε)*n)) := by
  obtain ⟨m,x,N,u⟩ := robust_family h positive
  refine ⟨m,x,N,fun n large => ?_⟩
  obtain ⟨hn,w⟩ := u n large
  refine ⟨hn,fun ε ep es => ?_⟩
  obtain ⟨a,b,c,l,r,cost⟩ := Total.encode_accuracy hn ep es
  refine ⟨_,_,a,b,c,?_⟩
  dsimp only
  rw [l,r]
  obtain ⟨count,charge,lim,g⟩ := w ε ep es
  refine ⟨rfl,counter_limit ep n _,count,charge,lim,fun I => ⟨fun z =>
    ⟨Nat.add_le_add cost ((g I).1 z).1,((g I).1 z).2⟩,?_⟩⟩
  have bad := (g I).2
  rw [mul_comm,← count] at bad
  refine high_chance _ _ (fun _ v => lt_of_not_ge v) (by omega : 1 ≤ n) ?_ bad
  rw [count]
  positivity

end Spanning.CertRead
