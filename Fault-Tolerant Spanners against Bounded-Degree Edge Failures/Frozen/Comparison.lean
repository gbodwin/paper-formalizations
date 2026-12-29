prelude
import Saturation
namespace Girth
open JointCover Corrected ExactOrder
variable {N f k q A t s J a r : Nat} {G H : List (Edge N)}
  {offset : Nat → Nat} {threshold limit : Nat → Nat → Nat}

/-- Any spanner with a smaller stretch satisfies the target predicate too. -/
theorem relax (sp : FaultSpanner id G H f t) {t' : Nat} (h : t ≤ t') :
    FaultSpanner id G H f t' := by
  refine ⟨sp.1,?_⟩
  intro F hn hl x y u hw
  exact Host.enlarge (fun _ he => he) (Nat.mul_le_mul_left u h) (sp.2 F hn hl x y u hw)

/-- The numerical upper bound is an explicit interface. -/
def Upper (N f k A : Nat) :=
  ∀ G : List (Edge N), Simple G → ∃ H, FaultSpanner id G H f (2*k-1) ∧
    H.length^k ≤ A^k * (f^(k-1) * N^(k+1))

/-- Multiplicative optimality at exactly stretch 2k-1.
No upper bound at that stretch is postulated inside the proof. -/
theorem optimal (hk : 0 < k) (hfn : f ≤ N) (lo : Lower k N f q)
    (up : Upper N f k A) :
    ∃ B : List (Edge N), Simple B ∧ Forced B f (2*k-1) ∧
      ∀ G : List (Edge N), Simple G → ∃ H, FaultSpanner id G H f (2*k-1) ∧
        ∀ D, FaultSpanner id B D f (2*k-1) → H.length ≤ A*q*D.length := by
  obtain ⟨B,hB,hF,hlo⟩ := lo
  refine ⟨B,hB,hF,?_⟩
  intro G hg
  obtain ⟨H,hsp,hs⟩ := up G hg
  refine ⟨H,hsp,?_⟩
  intro D hd
  have h := hlo D hd
  rw [Nat.min_eq_left hfn] at h
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp
  rw [Nat.mul_assoc,Nat.mul_pow A]
  exact Nat.le_trans hs (Nat.mul_le_mul_left _ h)

/-- Wherever the alternative construction attains stretch below 2k,
its exact size allowance must accommodate the lower bound. -/
theorem compare_corrected (lo : Lower k N f q) (hs : 0 < s) (hf : 0 < f)
    (scheme : Schedule offset threshold limit J a r) (h : limit N s < 2*k) :
    ∃ y, y^s ≤ 1024^s*N^(22+2050*r) ∧
      (min f N)^(k-1)*N^(k+1) ≤
        (q*((coefficient J+1)*f*N*y*(N.log2+101)^((a+1)*2050+10)))^k := by
  obtain ⟨B,hB,_,hlo⟩ := lo
  obtain ⟨_,sp,y,hy,hc⟩ := peeled_guarantee scheme id B (List.mem_finRange (n := N))
    (Balls.distinct_indices _) hB.distinct (fun _ _ he => he) hs hf
  simp only [List.length_finRange] at sp hy hc
  refine ⟨y,hy,?_⟩
  exact Nat.le_trans (hlo _ (relax sp (by omega))) (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left q hc) k)
end Girth
