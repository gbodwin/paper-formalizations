import Spanning.Index
import Mathlib.Order.Interval.Finset.Nat

/-! The first level of the sampler. Select a ticket uniformly among the
sum of the packed weights, then use one linear scan over the group headers. -/
namespace Spanning.Sampling
open Finset

def cumulative (w : ℕ → ℕ) (L : ℕ) := ∑ i ∈ range L, w i

def locate (w : ℕ → ℕ) (x : ℕ) : ℕ → Option ℕ
| 0 => none
| L+1 => if cumulative w L ≤ x then some L else locate w x L

theorem cumulative_step (w : ℕ → ℕ) (L : ℕ) :
    cumulative w (L+1) = cumulative w L + w L := sum_range_succ _ _

theorem cumulative_inc (w : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    cumulative w a ≤ cumulative w b := sum_le_sum_of_subset (range_mono h)

theorem found {w : ℕ → ℕ} {x L i : ℕ} (hi : i < L) (lt : x < cumulative w L) :
    locate w x L = some i ↔ cumulative w i ≤ x ∧ x < cumulative w (i+1) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [locate]
    by_cases eq : i = L
    · subst i
      split
      · exact iff_of_true rfl ⟨by assumption,lt⟩
      · rename_i sm
        have no : ∀ a, locate w x a = some L → L < a := by
          intro a
          induction a with
          | zero => simp [locate]
          | succ a ih' =>
            rw [locate]
            split
            · intro h
              have := Option.some.inj h
              omega
            · exact fun h => Nat.lt_succ_of_lt (ih' h)
        exact ⟨fun h => False.elim ((Nat.lt_irrefl _) (no _ h)),fun h => False.elim (sm h.1)⟩
    · have sm : i < L := by omega
      split
      · rename_i high
        have b := cumulative_inc w sm
        simp [Ne.symm eq,show ¬x < cumulative w (i+1) from not_lt.mpr (b.trans high)]
      · rename_i low
        exact ih sm (Nat.lt_of_not_ge low)

theorem tickets (w : ℕ → ℕ) {L i : ℕ} (hi : i < L) :
    ((range (cumulative w L)).filter fun x => locate w x L = some i).card = w i := by
  have eq : ((range (cumulative w L)).filter fun x => locate w x L = some i) =
      Ico (cumulative w i) (cumulative w (i+1)) := by
    ext x
    rw [mem_filter,mem_range,mem_Ico]
    exact ⟨fun h => (found hi h.1).mp h.2,fun h =>
      let a := lt_of_lt_of_le h.2 (cumulative_inc w hi)
      ⟨a,(found hi a).mpr h⟩⟩
  rw [eq,Nat.card_Ico,cumulative_step,Nat.add_sub_cancel_left]

variable {V : Type} {S : Finset V} {d : V → ℕ} {a : Index V} {L : ℕ}

def weightsAt (a : Index V) (i : ℕ) := (a i).weight

theorem Ok.cumulative_eq (ok : Ok a S d) (small : ∀ x ∈ S, d x < 2^L) :
    cumulative (weightsAt a) L = total S d := by
  have sub : indices S d ⊆ range L := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hs,nz⟩ := mem_filter.mp hx
    exact mem_range.mpr ((Nat.log_lt_of_lt_pow nz) (small x hs))
  rw [← weights S d]
  unfold cumulative weightsAt
  simp only [fun i => (ok i).mass]
  symm
  apply sum_subset sub
  intro i _ out
  have empty : groups S d i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact out (mem_image.mpr ⟨x,m,e⟩)
  simp [empty,total]

theorem Ok.ticket_distribution (ok : Ok a S d) (small : ∀ x ∈ S, d x < 2^L)
    {i : ℕ} (hi : i < L) :
    ((range (total S d)).filter fun x => locate (weightsAt a) x L = some i).card =
      total (groups S d i) d := by
  rw [← ok.cumulative_eq small,tickets _ hi]
  exact (ok i).mass

end Spanning.Sampling
