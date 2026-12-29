import LightEFTSpanners.StoredWeightMergeTrace
import Measured
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

variable {α : Type}

def mergeRun (cmp : α → α → Bool) : ℕ → List α → List α → List α × ℕ :=
  Nat.rec (fun _ _ => ([],0)) fun _ f xs ys =>
    match xs,ys with
    | [],l | l,[] => (l,2*l.length)
    | a::l,b::r =>
      if cmp a b then
        let z := f l (b::r)
        (a::z.1,8+z.2)
      else
        let z := f (a::l) r
        (b::z.1,8+z.2)

theorem mergeRun_spec (cmp : α → α → Bool) (k : ℕ) (xs ys : List α)
    (h : xs.length+ys.length ≤ k) :
    (mergeRun cmp k xs ys).1 = xs.merge ys cmp ∧
    (mergeRun cmp k xs ys).2 + 8*(xs.length+ys.length) ≤ 16*(xs.length+ys.length) := by
  induction k generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx,hy,mergeRun]
  | succ k ih =>
    match xs,ys with
    | [],l => simp [mergeRun];omega
    | a::l,[] => simp [mergeRun];omega
    | a::l,b::r =>
      simp only [List.length_cons] at h
      have h₁ := ih l (b::r) (by simp only [List.length_cons];omega)
      have h₂ := ih (a::l) r (by simp only [List.length_cons];omega)
      simp only [mergeRun,List.length_cons] at h₁ h₂
      rw [List.merge]
      by_cases hcmp : cmp a b = true
      · simp only [mergeRun,hcmp,ite_true,h₁.1,List.length_cons,true_and];omega
      · simp [mergeRun,hcmp,h₂.1];omega

def adjScan (p : Ports n m N) (A : Ids m) (x y : Fin N) : Bool :=
  decide (x ≠ y) && (decide (p.home x = p.home y) ||
    (List.finRange m).any (fun e => decide (e ∈ A ∧ p.key e = s(x,y))))

theorem adjScan_spec (p : Ports n m N) (A : Ids m) (x y : Fin N) :
    adjScan p A x y = true ↔ (p.up A).Adj x y := by
  change _ ↔ (x ≠ y ∧ p.home x = p.home y) ∨
    (LightSpanners.edgeGraph (A.image p.key)).Adj x y
  rw [← SimpleGraph.mem_edgeSet,LightSpanners.mem_edgeGraph]
  simp [adjScan,Sym2.mk_isDiag_iff]
  tauto

theorem filter_spec (p : Ports n m N) (A : Ids m) :
    (catalog N).filter (fun k => adjScan p A (ends k).1 (ends k).2) = keysOf (p.up A) := by
  unfold keysOf
  congr 1
  funext k
  exact Bool.eq_iff_iff.mpr ((adjScan_spec p A _ _).trans decide_eq_true_iff.symm)

end LightEFTSpanners.NativeWeighted.Layers.Tariff
