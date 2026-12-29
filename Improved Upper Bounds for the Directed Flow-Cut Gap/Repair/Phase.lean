import Repair.Scale
noncomputable section
namespace Directed.Pace
open Finset Adaptive Fair Ties Maker Witness
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U : Finset V} {w : Family V}
  {B : ℚ} {A L : ℝ} {s : Policy V}

/-- The printed epoch gate. A phase ends at a switch, exhaustion or a
halving of active mass. The algorithm continues, even when mass is zero. -/
theorem phase15 (legal : Legal G s) (v : OK G P U (real w) B) (live : P.Nonempty)
    (ha : 1 ≤ A) (hl : 1 ≤ L) (hn : L ≤ Fintype.card V) (hp : 2 ≤ Fintype.card V)
    (large : (Fintype.card V:ℝ)*(32*A)^3 < L^3)
    (hb : (0:ℝ) ≤ B) (ht : (B:ℝ) ≤ A*(1/L))
    (past : List (Finset V)) (log : Log V) (C : ℕ) :
    let n := Fintype.card V
    let D := n.log2+1
    let t := D*(C+4)
    let keep := continuing s past w B (logarithmic n)
    ∃ F : ℝ, 0 < F ∧ F^2 * L^3 ≤ (96*A*(D+1:ℝ)*logTwo n)^2 * (32*A)^5 * n^3 ∧
      (∀ bits, Code.fair bits (fun tape =>
        if flagged G P U w keep log t tape then 1 else 0) ≤ 1/(n:ℝ)^C) ∧
      ∀ tape, ¬flagged G P U w keep log t tape →
        ∀ k < P.card, ∀ Z ⊆ U,
          Code.read tape (prefixCode G w keep (k+1) log P U) = .emit Z →
          ∀ R ⊆ P, ∀ suffixLog, keep suffixLog R Z = true →
            (↑(k+1):ℝ) * W R Z (real w) ≤ 4*F*t*P.card ∧
            (2 * W R Z (real w) < W P U (real w) ∨
              (↑(k+1):ℝ) * W P U (real w) ≤ 8*F*t*P.card) := by
  intro n D t keep
  have hd : n ≤ 2^D := Nat.lt_log2_self.le
  obtain ⟨F,h,r,cfg,top⟩ := scale ha hl hn hd large (log_pos hp)
  refine ⟨F,cfg.fee,top,simultaneous v keep log live hd C,?_⟩
  intro tape safe k hk Z left read R sub l go
  exact active_policy cfg (logarithmic_spec (by omega)) legal v hb ht sub left go
    (fun alarm => safe ⟨k,mem_range.mpr hk,Z,read,alarm⟩)
end Directed.Pace
