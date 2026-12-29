import VeryFaulty.Probability
import Mathlib.Data.Finset.Max

/-! Deterministic hits for the two families of Section 2. We assume the
family has been enumerated. No bound on the time to enumerate scenarios. -/
namespace VeryFaulty.Source.Review2
open Finset
variable {V A : Type} [Fintype V] [LinearOrder V] (R : A → Finset V)
  (hn : 0 < Fintype.card V)

def good (U : Finset A) : Finset V :=
  univ.filter fun x => (∑ a ∈ U, (R a).card) ≤
    Fintype.card V * (U.filter fun a => x ∈ R a).card

include hn in
theorem available (U : Finset A) : (good R U).Nonempty := by
  have eq : (∑ x : V, (U.filter fun a => x ∈ R a).card) = ∑ a ∈ U, (R a).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [← card_filter]
    simp
  have hs : (univ : Finset V).Nonempty := card_pos.mp (by simpa using hn)
  have distribute (s : Finset V) (f : V → ℕ) :
      (∑ x ∈ s, Fintype.card V * f x) = Fintype.card V * ∑ x ∈ s, f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s fresh ih => rw [sum_insert fresh,sum_insert fresh,ih,Nat.mul_add]
  have h : (∑ _x : V, ∑ a ∈ U, (R a).card) ≤
      ∑ x : V, Fintype.card V * (U.filter fun a => x ∈ R a).card := by
    rw [distribute,eq,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  obtain ⟨x,hx,avg⟩ := exists_le_of_sum_le hs h
  exact ⟨x,mem_filter.mpr ⟨hx,avg⟩⟩

/-- First vertex covering at least the mean number of unhit sets. -/
def pick (hn : 0 < Fintype.card V) (U : Finset A) : V :=
  (good R U).min' (available R hn U)

def restSet (hn : 0 < Fintype.card V) (U : Finset A) :=
  U.filter fun a => pick R hn U ∉ R a

def greedy (hn : 0 < Fintype.card V) : ℕ → Finset A → Finset V
  | 0,_ => ∅
  | j+1,U => insert (pick R hn U) (greedy hn j (restSet R hn U))

theorem size (j : ℕ) (U : Finset A) : (greedy R hn j U).card ≤ j := by
  induction j generalizing U with
  | zero => simp [greedy]
  | succ j ih =>
    rw [greedy]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

theorem shrink (j r : ℕ) (U : Finset A) (large : ∀ a ∈ U, r ≤ (R a).card)
    (a : A) (ha : a ∈ U) (avoid : ∀ x ∈ greedy R hn j U, x ∉ R a) :
    Fintype.card V ^ j ≤ (Fintype.card V - r)^j * U.card := by
  induction j generalizing U with
  | zero => simpa using card_pos.mpr (show U.Nonempty from ⟨a,ha⟩)
  | succ j ih =>
    let W := restSet R hn U
    rw [greedy] at avoid
    have aw : a ∈ W := mem_filter.mpr ⟨ha,avoid _ (mem_insert_self _ _)⟩
    have step : Fintype.card V * W.card ≤ (Fintype.card V - r) * U.card := by
      have avg := (mem_filter.mp (show pick R hn U ∈ good R U from min'_mem _ _)).2
      have lb : r * U.card ≤ ∑ b ∈ U, (R b).card := by
        simpa [mul_comm] using (sum_le_sum large)
      have eq := congrArg (Fintype.card V * ·)
        (card_filter_add_card_filter_not (s:=U) (fun b => pick R hn U ∈ R b))
      rw [Nat.mul_add] at eq
      rw [Nat.sub_mul]
      unfold W restSet
      have := lb.trans avg
      omega
    have old := ih W (fun b hb => large b (mem_filter.mp hb).1) aw
      (fun x hx => avoid x (mem_insert_of_mem hx))
    rw [pow_succ,pow_succ,mul_assoc]
    apply (Nat.mul_le_mul_right _ old).trans
    rw [mul_assoc,mul_comm W.card]
    exact Nat.mul_le_mul_left _ step

variable [Fintype A]

def select (hn : 0 < Fintype.card V) (r k : ℕ) :=
  greedy R hn ((Fintype.card V/r+1)*k) (univ.filter fun a => r ≤ (R a).card)

theorem hits (r k : ℕ) (hr : 0 < r) (ha : Fintype.card A < 2^k) :
    (select R hn r k).card ≤ (Fintype.card V/r+1)*k ∧
    ∀ a, r ≤ (R a).card → ∃ x ∈ select R hn r k, x ∈ R a := by
  refine ⟨size _ _ _ _,?_⟩
  intro a h
  by_contra! avoid
  let n := Fintype.card V
  let U := univ.filter fun b => r ≤ (R b).card
  let d := n/r+1
  let j := d*k
  have big : n^j ≤ (n-r)^j * U.card :=
    shrink R hn j r U (fun b hb => (mem_filter.mp hb).2) a
      (mem_filter.mpr ⟨mem_univ _,h⟩) avoid
  have pos : 0 < (n-r)^j := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at big
    exact (Nat.pow_pos hn).not_ge big
  have hd : n ≤ d*r := by
    unfold d
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n/r)]
    have := Nat.div_add_mod n r
    have := Nat.mod_lt n hr
    omega
  have small := miss n r d k hn (h.trans (card_le_univ _)) hd
  rw [mul_comm] at small
  exact ((Nat.mul_lt_mul_left pos).mpr ((card_le_univ U).trans_lt ha)).not_ge
    (small.trans big)

variable {G : Rel V} {S T : Finset V} {t : V} {f r k : ℕ}

theorem suffixRound (pl : Plan G S t T) (sym : Bool) (hr : 0 < r)
    (ha : Fintype.card (Scenario V (f+1)) < 2^k) :
    let W := select (suffixes (f:=f+1) G sym t T) hn r k
    W.card ≤ (Fintype.card V/r+1)*k ∧
    ∀ J, Covers (prune G t T (Near G t 1 T)) sym (Near G t r T ∪ W) t J f →
      Covers G sym S t (Near G t 1 T ∪ J) (f+1) := by
  obtain ⟨small,hit⟩ := hits (suffixes G sym t T) hn r k hr ha
  exact ⟨small,with_sample pl sym _ hit⟩

theorem neighborhood (valid : Valid true G) (hr : 0 < r)
    (ha : Fintype.card (Scenario V f) < 2^k) :
    let W := select (fun z : Scenario V f => neighbors (alive G true (readFaults z)) z.1) hn r k
    W.card ≤ (Fintype.card V/r+1)*k ∧
    ∀ H, Sourcewise G true W f H →
      Additive G (plusLow G H r f) f 2 ∧
      (plusLow G H r f).card ≤ H.card + Fintype.card V*(r+2*f) := by
  obtain ⟨small,hit⟩ := hits (fun z => neighbors (alive G true (readFaults z)) z.1) hn r k hr ha
  refine ⟨small,fun _ sw => low_spec valid sw ?_⟩
  intro x F hc h
  obtain ⟨z,hz,hF⟩ := encode x F hc
  specialize hit z
  rw [hz,hF] at hit
  exact hit h
end VeryFaulty.Source.Review2
