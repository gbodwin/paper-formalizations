import Spanning.KAllFamily
import Spanning.ClientBindings
import Spanning.TotalReal

namespace Spanning.CertRead
open Memory Memory.Bounds Sampling Sampling.Machine State Finset Scales

def response {n : ℕ} (I : Input n) (ds : List (RAM.Local n)) :=
  I.graph.filter fun e => ((reader n).ordinary ds I.adj e.1 e.2).val

theorem response_eq {n : ℕ} {I : Input n} {ds : List (RAM.Local n)}
    {H : Graph (Vertex n)} (s : H ⊆ I.graph)
    (g : Adjacency.Answers (reader n) ds I H) : response I ds = H := by
  ext e
  rw [response,mem_filter,g.1]
  by_cases a : e ∈ I.graph
  · rw [canonical I.simple a,and_iff_right a]
  · exact iff_of_false (fun t => a t.1) (fun t => a (s t))

theorem response_safe {n k : ℕ} {I : Input n} {ds : List (RAM.Local n)}
    (h : always I k ds) :
    Adaptive.Works I (response I ds)
      (Adaptive.pair ((reader n).ordinary ds I.adj) ((reader n).promised ds))
      (k*(10*Nat.clog 2 n+13)+3) := by
  obtain ⟨_,_,⟨H,s,a⟩,t⟩ := h
  rw [response_eq s a]
  refine Adaptive.paired fun u v => ⟨a.1 u v,a.2 u v,?_,(t u v).2 _⟩
  exact (t u v).1.trans (by omega)

open Classical in
theorem adaptive_family {k : ℕ → ℕ} (h : Poly k) (positive : ∀ n, 1 ≤ k n) :
    Poly (multiplier k) ∧ Poly (queryBound k) ∧
    ∃ N, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ (ε : ℝ), 0 < ε → ε < 1 →
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let t := k n*cap n L R (L*99) (k n) + 4
    let T := BlockTape L (t/coinCost L)
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:ℝ) ≤ n*(multiplier k n:ℝ)/ε ∧
    ∀ I : Input n,
      (∀ z : T,
        let q := prepare I hn R (k n) z
        q.steps ≤ t+2 ∧ always I (k n) q.val ∧
        Adaptive.Works I (response I q.val)
          (Adaptive.pair ((reader n).ordinary q.val I.adj) ((reader n).promised q.val))
          (queryBound k n)) ∧
      n^81*(univ.filter fun z : T =>
        let H := response I (prepare I hn R (k n) z).val
        ¬(Certificate I.graph H (k n) ∧ (H.card : ℝ) ≤ k n*((1+ε)*n))).card ≤ 2^chargeBits L t := by
  obtain ⟨a,b,N,c⟩ := all_family (K := ℝ) h positive
  refine ⟨a,b,N,fun n large => ?_⟩
  obtain ⟨hn,w⟩ := c n large
  refine ⟨hn,?_⟩
  intro ε ep es L R t T
  obtain ⟨count,cost,steps,u⟩ := w ε ep es
  refine ⟨count,cost,steps,fun I => ⟨fun z =>
    ⟨((u I).1 z).1,((u I).1 z).2,response_safe ((u I).1 z).2⟩,?_⟩⟩
  apply le_trans _ ((u I).2.trans_eq count)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨m,bad⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨m,?_⟩
  rintro ⟨_,_,G,cert,small,ans⟩
  apply bad
  rw [response_eq cert.1 ans]
  exact ⟨cert,small⟩

end Spanning.CertRead
