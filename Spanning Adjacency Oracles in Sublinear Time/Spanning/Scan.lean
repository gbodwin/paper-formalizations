import Spanning.Ticket

/-! A single scan of the packed headers computes both the total and the
last group whose lower cumulative weight does not exceed the ticket.
The answer is used only for a ticket strictly below the total. -/
namespace Spanning.Sampling
open Finset

structure Header where
  mass : ℕ
  bucket : Option ℕ
  reads : ℕ

def scan (w : ℕ → ℕ) (x : ℕ) : ℕ → Header
| 0 => ⟨0,none,0⟩
| L+1 =>
  let prev := scan w x L
  ⟨prev.mass + w L,if prev.mass ≤ x then some L else prev.bucket,prev.reads+1⟩

theorem scan_eq (w : ℕ → ℕ) (x L : ℕ) :
    scan w x L = ⟨cumulative w L,locate w x L,L⟩ := by
  induction L with
  | zero => simp [scan,locate,cumulative]
  | succ L ih => rw [scan,ih,locate,cumulative_step]

theorem scan_live {w : ℕ → ℕ} {x L : ℕ} (lt : x < cumulative w L) :
    ∃ i < L, (scan w x L).bucket = some i ∧ 0 < w i := by
  rw [scan_eq]
  dsimp only
  induction L with
  | zero => simp [cumulative] at lt
  | succ L ih =>
    rw [cumulative_step] at lt
    rw [locate]
    split
    · exact ⟨L,Nat.lt_succ_self _,rfl,by omega⟩
    · obtain ⟨i,hi,eq,pos⟩ := ih (by omega)
      exact ⟨i,Nat.lt_succ_of_lt hi,eq,pos⟩

theorem scan_valid {V : Type} {S : Finset V} {d : V → ℕ} {a : Index V} {x L : ℕ}
    (ok : Ok a S d) (small : ∀ y ∈ S, d y < 2^L)
    (lt : x < total S d) :
    let w := weightsAt a
    let result := scan w x L
    result.reads = L ∧ result.mass = total S d ∧
      ∃ i < L, result.bucket = some i ∧ Band (groups S d i) d (2^(i+1)) ∧
        0 < (a i).count := by
  intro w result
  have h : x < cumulative w L := by rw [ok.cumulative_eq small]; exact lt
  obtain ⟨i,hi,eq,pos⟩ := scan_live h
  have live : (groups S d i).Nonempty := by
    by_contra empty
    change 0 < (a i).weight at pos
    rw [(ok i).mass,not_nonempty_iff_eq_empty.mp empty] at pos
    simp [total] at pos
  obtain ⟨y,hy⟩ := live
  obtain ⟨mem,e⟩ := Finset.mem_filter.mp hy
  have band := band_of_index (show i ∈ indices S d from Finset.mem_image.mpr ⟨y,mem,e⟩)
  refine ⟨?_,?_,i,hi,eq,band,?_⟩
  · simp only [result,scan_eq]
  · simp only [result,scan_eq,w,ok.cumulative_eq small]
  · rw [(ok i).size]
    exact Finset.card_pos.mpr band.live

end Spanning.Sampling
