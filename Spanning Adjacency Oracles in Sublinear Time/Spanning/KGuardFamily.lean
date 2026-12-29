import Spanning.KGuarded

namespace Spanning.CertRead
open Memory Memory.Bounds Sampling Sampling.Machine State Finset Scales
variable {n k L R d : ℕ}

def reliable (I : Input n) (k : ℕ) (ds : List (RAM.Local n)) :=
  ds.length ≤ k ∧ (∀ x ∈ ds, RAM.Readable x) ∧
  Certificate I.graph (robust I ds) k ∧
  Adjacency.Answers (guarded n) ds I (robust I ds) ∧
  Adaptive.Works I (robust I ds)
    (Adaptive.pair ((guarded n).ordinary ds I.adj) ((guarded n).promised ds))
    (k*(10*Nat.clog 2 n+13)+4)

theorem all_certificates (I : Input n) (hn : 2 ≤ n) (h : Limits n L R)
    (k : ℕ) (z : BlockTape L d) :
    reliable I k (prepare I hn R k z).val := by
  have a : always I k (prepare I hn R k z).val := returned_always h I _ _ _ z
  exact ⟨a.1,a.2.1,robust_certificate h I hn k z,guarded_answers a,guarded_adaptive a⟩

open Classical in
theorem robust_family {f : ℕ → ℕ} (h : Poly f) (positive : ∀ n, 1 ≤ f n) :
    Poly (multiplier f) ∧ Poly (fun n => queryBound f n + 1) ∧
    ∃ N, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ (ε : ℝ), 0 < ε → ε < 1 →
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let t := f n*cap n L R (L*99) (f n) + 4
    let T := BlockTape L (t/coinCost L)
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:ℝ) ≤ n*(multiplier f n:ℝ)/ε ∧
    ∀ I : Input n,
      (∀ z : T, (prepare I hn R (f n) z).steps ≤ t+2 ∧
        reliable I (f n) (prepare I hn R (f n) z).val) ∧
      n^81*(univ.filter fun z : T =>
        (f n:ℝ)*((1+ε)*n) < ((robust I (prepare I hn R (f n) z).val).card:ℝ)).card ≤
        2^chargeBits L t := by
  obtain ⟨a,b,N,c⟩ := all_family (K := ℝ) h positive
  refine ⟨a,b.add (constant 1),N,fun n large => ?_⟩
  obtain ⟨hn,w⟩ := c n large
  refine ⟨hn,?_⟩
  intro ε ep es L R t T
  obtain ⟨count,cost,steps,u⟩ := w ε ep es
  refine ⟨count,cost,steps,fun I => ⟨fun z =>
    ⟨((u I).1 z).1,all_certificates I hn (limits_for hn ep) _ z⟩,?_⟩⟩
  apply le_trans _ ((u I).2.trans_eq count)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨m,big⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨m,fun g => (not_lt_of_ge (no_abort (positive n) g)) big⟩

end Spanning.CertRead
