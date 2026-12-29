import VFTEmulators.FloodGrowth
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)

open Gadget (cutCount)
structure Example (c : Spec) (quota : ℕ) : Prop where
  large : Room c
  ordered : (queue c).Pairwise fun i j => W i ≤ W j
  once : (queue c).Nodup
  all : (queue c).toFinset = input c
  degree : ∀ i, (incidentList (queue c) i).length ≤ 2*c.d
  bucket : ∀ h : List (Sym2 (Node c)), h.Nodup → h.toFinset ⊆ input c →
    ∀ l, localAt (96*c.d) h l
  witness : ∀ (tape : PathCoins (Node c) c.d) e, e ∈ actualSpan tape →
    actualPred tape e (policy tape e)
  positive : 0 < Fintype.card (Tape c)
  violates : ∀ hd : 0 < c.d, Fintype.card (Tape c) ≤ 8192 * cutCount (fun t1 : Tape c =>
    ∀ τ ≤ quota, Reject.exceeds (scanView (Length.full hd t1)) u v c.d τ)

theorem cutMono {P Q : Tape c → Prop} (h : ∀ t1, P t1 → Q t1) : cutCount P ≤ cutCount Q :=
  card_le_card fun i m => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp m).2⟩

theorem exampleOf (o : Room c) {quota : ℕ} (bound : quota ≤ c.p*c.h) : Example c quota := by
  have nd : (queue c).Nodup := seqOrder.imp fun h e => h.ne (congrArg rank e)
  refine ⟨o,permitted,nd,?_,degree o _ nd queueInitial.2.1,oneBucket o,
    fun tape => valid tape o,?_,?_⟩
  · ext;exact List.mem_toFinset.trans seqMem
  · have hd : 0 < D := by have := posD o;omega
    exact Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨0,pow_pos hd _⟩⟩
  intro hd
  apply (failure hd o).trans
  apply Nat.mul_le_mul_left
  apply cutMono
  exact fun _ m τ a1 => m τ (a1.trans bound)

theorem interval {s m : ℕ} (large : 2^40 ≤ s)
    (lo : faults s^20 ≤ s^3*m) (hi : s^3*m ≤ faults s^21) :
    (family s m).f = 100*s^5 ∧ (family s m).d = s^3*m ∧
    Fintype.card (Node (family s m)) = faults s^59 ∧
    Example (family s m) (s^6) := by
  refine ⟨fsize large,rfl,fits large lo hi,exampleOf (room large lo hi) ?_⟩
  change s^6 ≤ s^5*s;rw [pow_succ]

theorem counterexample {s : ℕ} (large : 2^40 ≤ s) :
    let a₀ := family s (width s)
    a₀.f = 100*s^5 ∧ a₀.d = a₀.f^20 ∧ Fintype.card (Node a₀) = a₀.f^59 ∧
    a₀.d^3 = a₀.f * Fintype.card (Node a₀) ∧ Example a₀ (s^6) := by
  have b : s^3*width s ≤ faults s^21 := by
    rw [base]; have := largeF large;exact Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨f₀,d₀,n₀,e⟩ := interval large (base s).ge b
  dsimp only
  rw [fsize large,d₀,base,n₀]
  exact ⟨rfl,rfl,rfl,by ring,e⟩

theorem growing (C j r₀ : ℕ) (big : 40+100*C+2*j ≤ r₀) :
    let a₀ := family (tall r₀) (width (tall r₀))
    let n := Fintype.card (Node a₀)
    r₀ ≤ a₀.f ∧ a₀.d = a₀.f^20 ∧ n = a₀.f^59 ∧ a₀.d^3 = a₀.f*n ∧
    Example a₀ (C*a₀.f*(1+Nat.log 2 n)^j) := by
  have h : 2^40 ≤ tall r₀ := Nat.pow_le_pow_right (by decide)
    ((show 40 ≤ r₀ by omega).trans (Nat.le_of_lt Nat.lt_two_pow_self))
  obtain ⟨f₀,d₀,n₀,sc,e⟩ := counterexample h
  dsimp only
  refine ⟨?_,d₀,n₀,sc,exampleOf e.large ?_⟩
  · rw [f₀]
    have ps := Nat.pow_le_pow_right (show 0 < tall r₀ by omega) (by decide : 1 ≤ 5)
    rw [pow_one] at ps;have t₀ := tower (r₀:=r₀);omega
  rw [n₀,fsize h]
  exact (dominates big).trans (show tall r₀^6 ≤ tall r₀^5*tall r₀ by rw [pow_succ])

end
end VFTEmulators.Overflow
