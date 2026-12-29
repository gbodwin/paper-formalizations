import Spanning.Ticket
import Spanning.Retry

/-! Turn the counts for actual ticket, slot and threshold choices into the
one-attempt masses used in both rejection loops. -/
namespace Spanning.Sampling
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {d : V → ℕ} {a : Index V} {L : ℕ}

def slots (p : Packed V) (x : V) := (range p.count).filter fun i => p.slot i = x

theorem slot_card {p : Packed V} (v : p.Valid S d) {x : V} (hx : x ∈ S) :
    (slots p x).card = 1 := by
  have h : slots p x = {p.pos x} := by
    ext i
    rw [slots,mem_filter,mem_range,mem_singleton]
    constructor
    · intro m
      rw [← m.2,(v.read i m.1).2]
    · intro eq
      rw [eq]
      exact v.find x hx
  rw [h,card_singleton]

def threshold (B u : ℕ) := (range B).filter fun t => t < u

theorem threshold_eq {B u : ℕ} (h : u ≤ B) : (threshold B u).card = u := by
  have eq : threshold B u = range u := by
    ext i
    simp only [threshold,mem_filter,mem_range]
    exact ⟨And.right,fun lt => ⟨lt.trans_le h,lt⟩⟩
  rw [eq,card_range]

def oneSlot (p : Packed V) (B : ℕ) (d : V → ℕ) (x : V) : ℚ :=
  (slots p x).card / (p.count : ℚ) * ((threshold B (d x)).card / (B : ℚ))

def groupProb (a : Index V) (L i : ℕ) : ℚ :=
  let w := weightsAt a
  ((range (cumulative w L)).filter fun t => locate w t L = some i).card / (cumulative w L : ℚ)

omit [DecidableEq V] in
theorem Ok.group_mass (ok : Ok a S d) (small : ∀ x ∈ S, d x < 2^L)
    {i : ℕ} (hi : i < L) : groupProb a L i = (total (groups S d i) d : ℚ) / total S d := by
  unfold groupProb
  dsimp only
  rw [ok.cumulative_eq small,ok.ticket_distribution small hi]

theorem Ok.slot_mass (ok : Ok a S d) {i : ℕ} {x : V} (hx : x ∈ groups S d i) :
    oneSlot (a i) (2^(i+1)) d x = tryVertex (groups S d i) d (2^(i+1)) x := by
  obtain ⟨s,eq⟩ := mem_filter.mp hx
  have h := band_of_index (show i ∈ indices S d from mem_image.mpr ⟨x,s,eq⟩)
  rw [oneSlot,slot_card (ok i) hx,threshold_eq (h.deg x hx).2.le,(ok i).size,Nat.cast_one]
  rfl

def accepted (a : Index V) (S : Finset V) (d : V → ℕ) (i : ℕ) :=
  ∑ x ∈ groups S d i, oneSlot (a i) (2^(i+1)) d x

theorem Ok.accept_eq (ok : Ok a S d) (i : ℕ) :
    accepted a S d i = accept (groups S d i) d (2^(i+1)) :=
  sum_congr rfl (fun _ hx => ok.slot_mass hx)

theorem Ok.slot_tail (ok : Ok a S d) {i : ℕ} (hi : i ∈ indices S d) (k : ℕ) :
    (1 - accepted a S d i)^k * 2^k ≤ 1 := by
  rw [ok.accept_eq]
  have h := (band_of_index hi).accept
  exact (no_return _ h.1 h.2 k).2

theorem Ok.oriented_mass (ok : Ok a S d) (small : ∀ x ∈ S, d x < 2^L)
    {i : ℕ} {x : V} (hx : x ∈ groups S d i) :
    groupProb a L i * (oneSlot (a i) (2^(i+1)) d x / accepted a S d i) *
      (1 / (d x : ℚ)) = 1 / (total S d : ℚ) := by
  obtain ⟨s,eq⟩ := mem_filter.mp hx
  have h := band_of_index (show i ∈ indices S d from mem_image.mpr ⟨x,s,eq⟩)
  obtain ⟨mem,nz⟩ := mem_filter.mp s
  have lt : i < L := eq ▸ Nat.log_lt_of_lt_pow nz (small x mem)
  rw [ok.group_mass small lt,ok.slot_mass hx,ok.accept_eq]
  exact h.uniform _ hx

end Spanning.Sampling
