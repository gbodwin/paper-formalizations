import LocalError.WideCap
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ} {vs : List V}

def wide_sampleTape (vs : List V) (k : ℕ) {j : ℕ} (tape : Fin j → V → Fin t) : Result V t :=
  consume vs (min k t) (cap vs.length t k) j tape

variable {j : ℕ}
theorem wide_sample_spec (vs : List V) (hn : vs.Nodup) (hv : vs.toFinset = univ)
    (k : ℕ) (f : Fin j → V → Fin t) :
    let o := wide_sampleTape vs k f
    let S := space V t k
    o.label = firstLabel S j f ∧ o.attempts = draws S j f ∧
    ∀ g, o.label = some g → g ∈ S ∧ o.chosen.Nodup ∧ o.chosen.toFinset = roots (cut t k) g := by
  have hl : vs.length = Fintype.card V := by rw [← List.toFinset_card_of_nodup hn,hv,card_univ]
  unfold wide_sampleTape
  induction j with
  | zero => simp [consume,firstLabel,draws]
  | succ j ih =>
    obtain ⟨hd,hr,hc⟩ := collect_roots vs hn hv k (f 0)
    have hm : (collect (min k t) (f 0) vs).count ≤ cap vs.length t k ↔
        f 0 ∈ space V t k := by simp [hc,hl,space,accepts]
    obtain ⟨ha,hb,hi⟩ := ih (Fin.tail f)
    by_cases h : f 0 ∈ space V t k
    · simp [consume,firstLabel,draws,hm,h,hd,hr]
    · simp [consume,firstLabel,draws,hm,h,ha,hb,Nat.add_comm]
      simpa [ha] using hi


def wide_passed (V : Type) [Fintype V] [DecidableEq V] (t k : ℕ) :=
  event (space V t k) (horizon (Fintype.card V) t k) (space V t k)

def wide_picked (vs : List V) (f : Tape V t k) : Finset V := (wide_sampleTape vs k f).chosen.toFinset

theorem wide_halfPass (k : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    Fintype.card (Tape V t k) ≤ 2*(wide_passed V t k).card := by
  by_cases hk : k = 0
  · subst k
    have hs : space V t 0 = univ := by
      ext f
      simp [space,accepts,roots,Bernoulli.cut,cap]
    have hh : 0 < horizon (Fintype.card V) t 0 := by simp [horizon,ht]
    have he : wide_passed V t 0 = univ := by
      unfold wide_passed
      rw [hs]
      generalize horizon (Fintype.card V) t 0 = i at *
      cases i with
      | zero => omega
      | succ i =>
        ext f
        simp [event_mem,firstLabel]
    rw [he,card_univ]
    unfold Tape
    omega
  have hm := accepts_three k ht hn
  have hb : 2*2 ≤ horizon (Fintype.card V) t k := by
    have := Nat.mul_pos hn (lt_min (Nat.pos_of_ne_zero hk) ht)
    unfold horizon
    omega
  simpa only [Tape,Fintype.card_fun,Fintype.card_fin,wide_passed] using
    enough (space V t k) _ 2 (by decide) hb (expected _ 2 (by omega) _)

theorem wide_passed_live (k : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    (wide_passed V t k).Nonempty := by
  have he := wide_halfPass k ht hn
  have hp : 0 < Fintype.card (Tape V t k) := by
    simp only [Tape,Fintype.card_fun,Fintype.card_fin]
    positivity
  exact card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le he))


theorem roots_bound (hd : vs.Nodup) (hv : vs.toFinset = univ) (f : Tape V t k)
    (h : f ∈ wide_passed V t k) :
    (wide_picked vs f).card ≤ cap (Fintype.card V) t k := by
  obtain ⟨a,ha,he⟩ := event_mem.mp h
  obtain ⟨hl,_,hs⟩ := wide_sample_spec vs hd hv k f
  rw [wide_picked,(hs a (hl.trans he)).2.2]
  exact (mem_filter.mp ha).2

/-- The additional scalar multiplication per call is charged separately in Raised.total. -/
theorem raw_bill (hd : vs.Nodup) (hv : vs.toFinset = univ) (f : Tape V t k) :
    operations (wide_sampleTape vs k f) ≤ 3 + (3*Fintype.card V+1)*horizon (Fintype.card V) t k := by
  let o := wide_sampleTape vs k f
  obtain ⟨ha,hb,hi⟩ := consume_work vs (min k t) (cap vs.length t k) _ f
  change o.tests = vs.length*o.attempts at hb
  change o.insertions ≤ o.tests at hi
  change o.attempts ≤ horizon _ _ _ at ha
  have hl : vs.length = Fintype.card V := by rw [← List.toFinset_card_of_nodup hd,hv,card_univ]
  change operations o ≤ _
  rw [operations,add_mul,one_mul,mul_assoc]
  have := Nat.mul_le_mul_left vs.length ha
  rw [hl] at hb this
  omega
end LocalError.Raised
