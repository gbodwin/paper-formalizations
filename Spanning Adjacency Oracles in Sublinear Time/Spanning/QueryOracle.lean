import Spanning.QuerySafe
import Spanning.Fraction

/-! Upper part of Theorem 1.1 with preprocessing measured in probes
and fair bits. The query register program is uniform across tapes. -/
namespace Spanning.RAM
open Random Random.Port Sampling Sampling.Machine State Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K]

def Matches (I : Input n) (ε : K) (y : Option (Result n)) :=
  ∃ x G, y = some x ∧ Spans I.graph G ∧ (G.card : K) ≤ (1+ε)*n ∧
    (∀ u v, ordinaryAnswer x.code I u v = true ↔ key u v ∈ G) ∧
    (∀ u v, key u v ∈ I.graph → (answer x.code u v = true ↔ key u v ∈ G))

theorem matches_of_good (I : Input n) (ε : K) (D U B : ℕ) (y : Option (Result n))
    (h : ¬Random.error I ε D U B y) : Matches I ε y := by
  cases y with
  | none => exact False.elim (h trivial)
  | some x =>
    rw [Random.error] at h
    obtain ⟨_,_,_,G,s,c,ordinary,promised⟩ := not_not.mp h
    refine ⟨x,G,rfl,s,c,?_,?_⟩
    · intro u v
      rw [ordinaryAnswer_eq]
      exact (ordinary u v).1
    · intro u v e
      rw [answer_eq]
      exact (promised u v e).1

variable [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

open Classical in
theorem main_probe_bound (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    Fintype.card (Tape n L R) = 2^(bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    ((depth n L R+n : ℕ) : K) ≤ 128000*n*(L:K)^4/ε ∧
    ∀ I : Input n,
      (∀ a, let y := (protocol hn L R a).run I
            y.2 ≤ depth n L R+n ∧ ∀ x, y.1 = some x → Readable x.code) ∧
      (univ.filter fun a => ¬Matches I ε ((protocol hn L R a).run I).1).card * n^95 ≤
        Fintype.card (Tape n L R) := by
  intro L R
  obtain ⟨c,b,p,k⟩ := probe_oracle hn ep es
  refine ⟨c,b,p,?_⟩
  intro I
  refine ⟨fun a => ⟨(k I).1 a,fun _ h => decoder_safe hn R a I h⟩,?_⟩
  apply fraction _ _ _ (k I).2
  intro a
  let D := drawsBound n L R (L*99)
  let U := changesBound n L
  let B := (n+L)*(height n+1)
  let y := ((protocol hn L R a).run I).1
  change (if ¬Matches I ε y then (1:ℚ) else 0) ≤ loss I ε D U B y
  rw [← indicator]
  dsimp only
  by_cases h : Random.error I ε D U B y
  · rw [ite_eq_left h]
    split <;> norm_num
  · rw [ite_eq_right h,ite_eq_right (not_not.mpr (matches_of_good I ε D U B y h))]

end Spanning.RAM
