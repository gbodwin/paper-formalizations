import VeryFaulty.Scope
import VeryFaulty.WeightedLower

/-! A deterministic adaptive word-probe model. A batch produces the shared
answer function. The input-dependent information is exactly m words of w
bits each. There is no charge for local computation and no free advice
depending on the stored graph. -/
namespace VeryFaulty
abbrev Mem (w m : ℕ) := Fin m → Fin (2^w)
inductive Probe (w m : ℕ) (α : Type) where
  | out (answer : α)
  | read (i : Fin m) (next : Fin (2^w) → Probe w m α)
namespace Probe
variable {w m t : ℕ} {α : Type}
def eval : Probe w m α → Mem w m → α
  | out a, _ => a
  | read i next, M => (next (M i)).eval M
def cost : Probe w m α → Mem w m → ℕ
  | out _, _ => 0
  | read i next, M => (next (M i)).cost M + 1

def record (P : Probe w m α) (M : Mem w m) : (t : ℕ) → Mem w t
  | 0 => Fin.elim0
  | t+1 => match P with
    | out _ => fun _ => ⟨0,by positivity⟩
    | read i next => Fin.cons (M i) ((next (M i)).record M t)

def play (P : Probe w m α) : (t : ℕ) → Mem w t → Option α
  | 0,_ => match P with
    | out a => some a
    | read _ _ => none
  | t+1,D => match P with
    | out a => some a
    | read _ next => (next (D 0)).play t (fun i => D i.succ)

theorem replay (P : Probe w m α) (M : Mem w m) (h : P.cost M ≤ t) :
    P.play t (P.record M t) = some (P.eval M) := by
  induction t generalizing P with
  | zero => cases P <;> simp [play,eval,cost] at *
  | succ t ih =>
    cases P with
    | out => simp [play,eval]
    | read i next =>
      simp only [cost,Nat.succ_le_succ_iff] at h
      simpa only [play,record,Fin.cons_zero,Fin.cons_succ,eval] using ih (next (M i)) h

theorem capacity (w m : ℕ) : Fintype.card (Mem w m) < 2^(w*m+1) := by
  rw [show Fintype.card (Mem w m) = 2^(w*m) by
    simp [Mem,pow_mul]]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- Every reachable batch answer factors through the bounded transcript. -/
def decode (P : Probe w m α) (fallback : α) (D : Mem w t) : α :=
  (P.play t D).getD fallback

theorem decode_correct (P : Probe w m α) (a : α) (M : Mem w m) (h : P.cost M ≤ t) :
    P.decode a (P.record M t) = P.eval M := by simp [decode,replay P M h]
end Probe

open Crossing
theorem probes44 {n k w m t : ℕ} (h : 2*k ≤ n) (hk : 0 < k)
    (enc : Edges (Fin n) → Mem w m)
    (P : Probe w m (Edges (Fin n) → Set ℕ))
    (ok : ∀ B, ExactDSO enc P.eval (graph h true B) (cost k)
      (L h (zero hk)) (R h (zero hk)) 2)
    (lim : ∀ B, P.cost (enc (graph h true B)) ≤ t) :
    k^2 ≤ w*m ∧ k^2 ≤ w*t := by
  constructor
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [Mem,Fintype.card_fun,pow_mul] using state_count h hk enc P.eval ok
  · let Q := fun E => P.record (enc E) t
    let D : Mem w t → Edges (Fin n) → Set ℕ := P.decode (fun _ => ∅)
    have hq (B) : ExactDSO Q D (graph h true B) (cost k)
        (L h (zero hk)) (R h (zero hk)) 2 := by
      intro F sub hc
      simp only [Q,D,P.decode_correct _ _ (lim B)]
      exact ok B sub hc
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [Mem,Fintype.card_fun,pow_mul] using state_count h hk Q D hq

namespace Unit
variable {V I J R : Type} [DecidableEq V] [DecidableEq R] [Fintype R]
  [Fintype V] [Fintype I] [Fintype J]
  {E : Edges V} {X : I → V} {Y : J → V} {x : R → I} {y : R → J}
  {B : R → Edges V} {L g β d e : ℕ}

theorem probes36 (h : Ownership E X Y x y L g B) (hg : 2*β < g)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e^2) :
    ∃ (U : Finset R) (A : Frame V I J), Fintype.card R ≤ (2*L-1)*U.card ∧
      Fintype.card V ≤ Fintype.card A.N ∧
      Fintype.card A.N ≤ Fintype.card V + overhead d 1 g + overhead e 2 g ∧ A.s ≠ A.t ∧
      let G := fun b => A.graph (pruning E (fun i : U => B i.val) b)
      (∀ b, Clean (G b)) ∧
      ∀ (w m t : ℕ) (enc : Edges A.N → Mem w m) (P : Probe w m (Edges A.N → Set ℕ)),
        (∀ b, Approx enc P.eval (G b) A.s A.t 3 β) →
        (∀ b, P.cost (enc (G b)) ≤ t) → U.card ≤ w*m ∧ U.card ≤ w*t := by
  obtain ⟨U,A,sz,lo,hi,hst,hc,lower⟩ := selection36 h hg hd he hi hj
  refine ⟨U,A,sz,lo,hi,hst,hc,?_⟩
  intro w m t enc P ok lim
  refine ⟨(lower _ _ (Probe.capacity w m) enc P.eval ok).1,?_⟩
  refine (lower _ _ (Probe.capacity w t) (fun E => P.record (enc E) t)
    (P.decode (fun _ => ∅)) ?_).1
  intro b F sub hs a
  rw [P.decode_correct _ _ (lim b)]
  exact ok b sub hs a
end Unit
end VeryFaulty
