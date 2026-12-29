import PairFour.Probability
import PairFour.Greedy
open Finset
namespace WA.Exec.Demand
open Four (remaining remain_iff remain_eq)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ}
local notation "n" => Fintype.card V

abbrev Batches (V : Type) := List (List (Proposal V))
abbrev Tape (V : Type) := List (Batches V)

def attempt (N : Network V) (P : Finset (V × V)) (q : ℕ) : Batches V → Option (Accepted V)
  | [] => none
  | b::bs =>
    match batch N P q ∅ (b.take 686) with
    | none => attempt N P q bs
    | some a => some a

theorem exhausted (bs : Batches V) :
    attempt N P q bs = none ↔ ∀ b ∈ bs, batch N P q ∅ (b.take 686) = none := by
  induction bs with
  | nil => simp [attempt]
  | cons b bs ih =>
    cases e : batch N P q ∅ (b.take 686) <;> simp [attempt,e,ih]

theorem first {bs : Batches V} {a : Accepted V} (e : attempt N P q bs = some a) :
    ∃ before b after, bs = before ++ b::after ∧ attempt N P q before = none ∧
      batch N P q ∅ (b.take 686) = some a := by
  induction bs with
  | nil => simp [attempt] at e
  | cons b bs ih =>
    rw [attempt] at e
    split at e
    · rename_i fail
      obtain ⟨l,x,r,rfl,ex,h⟩ := ih e
      exact ⟨b::l,x,r,rfl,by simp [attempt,fail,ex],h⟩
    cases e
    exact ⟨[],b,bs,rfl,rfl,by assumption⟩

noncomputable section
def bundles (V : Type) : (j : ℕ) → Draw (Draw (Proposal V) 686) j → Batches V
  | 0, _ => []
  | j+1, (b,bs) => Two.tape _ 686 b :: bundles V j bs

theorem exhaustion_bound (N : Network V) (hn : 0 < n) (hq : 0 < q)
    (pos : 0 < #P) (hp : #P ≤ q^7) (j : ℕ) :
    (draws (draws (law V q) 686) j).prob
      (fun z => attempt N P q (bundles V j z) = none) ≤ (1/4:ℝ)^j := by
  let μ := draws (law V q) 686
  induction j with
  | zero =>
    rw [pow_zero]
    exact ((draws μ 0).mono (fun _ => ind_le _)).trans ((Law.const ..).le)
  | succ j ih =>
    let f := fun b => batch N P q ∅ (Two.tape _ 686 b) = none
    let g := fun z => attempt N P q (bundles V j z) = none
    rw [draws,pow_succ' (1/4:ℝ) j]
    apply le_trans _ ((μ.joint (draws μ j) f g).le.trans
      (mul_le_mul (batch686 N hn hq pos hp) ih ((draws μ j).nnProb g) (by positivity)))
    apply Law.prob_mono
    rintro ⟨b,z⟩ e
    rw [bundles,exhausted] at e
    have h := e _ List.mem_cons_self
    rw [List.take_of_length_le (Two.tape_length _ 686 b).le] at h
    exact ⟨h,(exhausted _).mpr (fun r hr => e r (List.mem_cons_of_mem _ hr))⟩
end

/-- A zero count records deterministic fallback. -/
def phase (N : Network V) (P : Finset (V × V)) (bs : Batches V) : Accepted V :=
  let d := seventh #P
  match attempt N P d bs with
  | none => ⟨fallback N P d,0,[roots N P d]⟩
  | some a => a

def coeff (C : Tape V) : ℕ := if C.isEmpty then 57663 else 403368

theorem phase_spec (N : Network V) (pos : 0 < #P) (C : Tape V) :
    let A := phase N P (C.headD [])
    A.graph ⊆ N.E ∧ #A.graph ≤ coeff C*n*(seventh #P)^2 ∧
      128*#(remaining N P A.graph) ≤ #P ∧
      (A.used = 0 ↔ attempt N P (seventh #P) (C.headD []) = none) := by
  have hn : 0 < n := by
    have h : #P ≤ n*n := by simpa using card_le_univ P
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    simp at h
    simp [h] at pos
  let d := seventh #P
  have hq := seventh_pos pos
  have hp := (seventh_bounds #P).1
  unfold phase
  dsimp only
  cases h : attempt N P (seventh #P) (C.headD []) with
  | none =>
    obtain ⟨sub,sz,small⟩ := fallback_spec N hn pos hq hp
    have le : 57663 ≤ coeff C := by unfold coeff; split <;> decide
    exact ⟨sub,sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)),by dsimp; omega,by simp⟩
  | some a =>
    have c : coeff C = 403368 := by
      cases C with
      | nil => simp [attempt] at h
      | cons => rfl
    obtain ⟨_,b,_,_,_,e⟩ := first h
    obtain ⟨sub,sz,small,used,ct,_⟩ := batch_spec hp (empty_subset _) e
    have le : a.used ≤ 686 := ct.trans (List.length_take_le ..)
    rw [card_empty,zero_add] at sz
    rw [c]
    exact ⟨sub,sz.trans ((Nat.mul_le_mul_right _ le).trans (by apply le_of_eq; ring)),small,
      by simp [Nat.ne_of_gt used]⟩

end WA.Exec.Demand
