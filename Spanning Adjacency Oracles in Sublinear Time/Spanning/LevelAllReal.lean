import Spanning.LevelEncoding
import Spanning.GrowthFamily
import Spanning.FairHigher

namespace Spanning.Levels
open Finset Scales
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K]

open Classical in
theorem encoded_family {k : ℕ → ℕ} (a : Poly k) :
    ∃ t e N, Poly t ∧ Poly e ∧ ∀ n ≥ N, ∀ (ρ : K), 1 ≤ ρ →
      ∃ A B, Encodes ρ n A B ∧ ∀ (I : Input n) (r : K),
      1 ≤ r → r^(k n+1) = n →
      let j := Nat.clog 2 n*100
      let m := counts I j A B
      n^93*(univ.filter fun x : Toss I (k n) j m =>
        ¬∀ u, Bound I (k n) (t n) (e n) r ρ (numerical I (k n) j A B x u)).card ≤
        Fintype.card (Toss I (k n) j m) := by
  obtain ⟨N,u⟩ := (a.add (constant 1)).eventual
  obtain ⟨time,size⟩ := factors_poly a
  refine ⟨_,_,N,time,size,?_⟩
  intro n hn ρ hp
  obtain ⟨large,le⟩ := u n hn
  obtain ⟨A,B,ok⟩ := encoding_exists large hp
  refine ⟨A,B,ok,fun I r hr er => ?_⟩
  intro j m
  apply le_trans _ (encoded_input ok I large le hr er hp)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mem,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem,fun v => bad fun init => ?_⟩
  obtain ⟨fee,q,H,eq,s,stretch,count⟩ := v init
  exact ⟨fee.trans (time_scale I large hp (k n) j),q,H,eq,s,stretch,
    count.trans (card_scale n (k n) j hr hp)⟩

end Spanning.Levels
