import VFTEmulators.PriceSetup
namespace VFTEmulators.Dual
open Finset Cover
noncomputable section

def freeze {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) : I → ℕ :=
  let rows := univ.toList.map fun i => (i,w i)
  fun i => ((rows.filterMap fun z => if z.1 = i then some z.2 else none).head?).getD 0

theorem frozen {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) : freeze w = w := by
  funext i
  let rows := univ.toList.map fun j => (j,w j)
  let L := rows.filterMap fun z => if z.1 = i then some z.2 else none
  have m : w i ∈ L := List.mem_filterMap.mpr ⟨(i,w i),
    List.mem_map.mpr ⟨i,by simp,rfl⟩,by simp⟩
  change L.head?.getD 0 = _
  cases eq : L.head? with
  | none => rw [List.head?_eq_none_iff.mp eq] at m; contradiction
  | some n =>
    obtain ⟨p,mem,he⟩ := List.mem_filterMap.mp (show n ∈ L from List.mem_of_mem_head? eq)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    simp at he
    exact he.2.symm.trans (congrArg w he.1)

variable {V : Type} [DecidableEq V] [Fintype V]
local notation "N" => Fintype.card V

def width (n : ℕ) := n+n*n+1
def passTicks (n : ℕ) := 128 * width n * width n
def probeTicks (n k visits : ℕ) := 128 * (width n + k + 1) * (1+visits)
def roundTicks (n k : ℕ) :=
  4*passTicks n + 128*(width n+k+1)*(n*n*(2*k)+1+searchBound n k)

def residual (H : Graph V) (x y : V) (k : ℕ) :
    ℕ → (Resource V → ℕ) → SetR V × ℕ
  | 0,w => (zeroes w,passTicks N)
  | t+1,w =>
    let X := zeroes w
    let spent := ∑ q, probeTicks N k (probeWork H x y k X q)
    match separate H x y k X with
    | none => (X,passTicks N + spent)
    | some A =>
      let δ := least w A
      let r := residual H x y k t (freeze (pay w A δ))
      (r.1,4*passTicks N + spent + r.2)

theorem residual_ok (H : Graph V) (x y : V) (k t : ℕ) (w : Resource V → ℕ) :
    (residual H x y k t w).1 = (ascend H x y k t w).1 ∧
    (residual H x y k t w).2 ≤ t * roundTicks N k + passTicks N := by
  induction t generalizing w with
  | zero => simp [residual,ascend]
  | succ t ih =>
    have a : 4*passTicks N + (∑ q, probeTicks N k (probeWork H x y k (zeroes w) q))
        ≤ roundTicks N k := by
      simp only [probeTicks,← mul_sum,sum_add_distrib,sum_const,card_univ,
        query_count,Nat.nsmul_eq_mul,mul_one,roundTicks]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (search_work ..) _)) _
    rw [residual,ascend,Nat.succ_mul t]
    cases eq : separate H x y k (zeroes w) with
    | none => exact ⟨rfl,by dsimp only;omega⟩
    | some A =>
      simp only [frozen]
      obtain ⟨e,b⟩ := ih (pay w A (least w A))
      exact ⟨e,by omega⟩
end
end VFTEmulators.Dual
