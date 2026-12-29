import LocalError.LabelScan
namespace LocalError.Bernoulli
open Finset
variable {Ω V : Type} [DecidableEq Ω] {t j : ℕ}

def firstLabel (S : Finset Ω) : (j : ℕ) → (Fin j → Ω) → Option Ω
  | 0,_ => none
  | j+1,f => if f 0 ∈ S then some (f 0) else firstLabel S j (Fin.tail f)

theorem timeout (S : Finset Ω) (f : Fin j → Ω) (h : firstLabel S j f = none) :
    draws S j f = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hm : f 0 ∈ S
    · simp [firstLabel,hm] at h
    simp [firstLabel,hm] at h
    simp [draws,hm,ih _ h,Nat.add_comm]

variable [Fintype V] [DecidableEq V]

theorem collect_roots (vs : List V) (hn : vs.Nodup) (hv : vs.toFinset = univ)
    (k : ℕ) (f : V → Fin t) :
    let b := collect (min k t) f vs
    b.chosen.Nodup ∧ b.chosen.toFinset = roots (cut t k) f ∧
      b.count = (roots (cut t k) f).card := by
  intro b
  obtain ⟨he,hc,_⟩ := collect_spec (min k t) f vs
  have hd : b.chosen.Nodup := by unfold b; rw [he]; exact hn.filter _
  have hr : b.chosen.toFinset = roots (cut t k) f := by
    unfold b
    rw [he,List.toFinset_filter,hv]
    ext v
    simp [roots,cut]
  exact ⟨hd,hr,hc.trans ((List.toFinset_card_of_nodup hd).symm.trans (congrArg card hr))⟩

theorem sample_spec (vs : List V) (hn : vs.Nodup) (hv : vs.toFinset = univ)
    (k : ℕ) (f : Fin j → V → Fin t) :
    let o := sampleTape vs k f
    let S := pool V (cut t k)
    o.label = firstLabel S j f ∧ o.attempts = draws S j f ∧
    ∀ g, o.label = some g → g ∈ S ∧ o.chosen.Nodup ∧ o.chosen.toFinset = roots (cut t k) g := by
  have hl : vs.length = Fintype.card V := by rw [← List.toFinset_card_of_nodup hn,hv,card_univ]
  unfold sampleTape
  induction j with
  | zero => simp [consume,firstLabel,draws]
  | succ j ih =>
    obtain ⟨hd,hr,hc⟩ := collect_roots vs hn hv k (f 0)
    have hm : (collect (min k t) (f 0) vs).count ≤ vs.length * min k t / t ↔
        f 0 ∈ pool V (cut t k) := by simp [hc,hl,pool,accepts,cut_card]
    obtain ⟨ha,hb,hi⟩ := ih (Fin.tail f)
    by_cases h : f 0 ∈ pool V (cut t k)
    · simp [consume,firstLabel,draws,hm,h,hd,hr]
    · simp [consume,firstLabel,draws,hm,h,ha,hb,Nat.add_comm]
      simpa [ha] using hi

theorem totalWork (vs : List V) (hn : vs.Nodup) (hv : vs.toFinset = univ)
    (ht : 0 < t) (hp : 0 < Fintype.card V) (k j : ℕ) :
    (∑ f : Fin j → V → Fin t, operations (sampleTape vs k f)) ≤
      (3 + (3*vs.length+1)*(vs.length*min k t+t))*(t^vs.length)^j := by
  have hl : vs.length = Fintype.card V := by rw [← List.toFinset_card_of_nodup hn,hv,card_univ]
  have h := drawBudget V (cut t k) ht hp j
  rw [cut_card,← hl] at h
  apply (sum_le_sum (s := univ) (fun f _ => (work vs k (j := j) (t := t) f).2.2.2.1)).trans
  simp_rw [fun f => (sample_spec vs hn hv k (t := t) (j := j) f).2.1]
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← hl]
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (3*vs.length+1) h) _).trans
  exact le_of_eq (by ring)

end LocalError.Bernoulli
