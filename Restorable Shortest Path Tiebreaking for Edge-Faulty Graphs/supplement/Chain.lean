import Schedule
import QueueTrace

namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget
variable {n c σ H bits j t k : Nat} {x : Fin n} {N : List (Fin n)}
abbrev Lines (n : Nat) := Fin n → Fin n → Block

def cat (A B : Lines n) : Lines n := fun u v => A u v ++ B u v

def Recv (N : List (Fin n)) (x : Fin n) (A B : Lines n) :=
  ∀ y ∈ N, A y x = B y x

def Fixed (A : Lines n) (k : Nat) := ∀ u v, (A u v).length = k

structure Safe (N : List (Fin n)) (x : Fin n) (A B : Lines n) (post : Prop) : Prop where
  send : ∀ t, (∀ y ∈ N, (A y x).take t = (B y x).take t) →
    ∀ y, (A x y).take (t+1) = (B x y).take (t+1)
  done : Recv N x A B → post

variable {A B C D : Lines n} {p q : Prop}
theorem Safe.weaken (h : Safe N x A B p) (f : p → q) : Safe N x A B q :=
  ⟨h.send,fun r => f (h.done r)⟩
theorem fixed_out (h : ∀ y, A x y = B x y) (f : Recv N x A B → p) :
    Safe N x A B p := ⟨fun _ _ y => congrArg _ (h y),f⟩

theorem Fixed.cat (ha : Fixed A k) (hb : Fixed B j) : Fixed (cat A B) (k+j) := by
  intro u v
  simp only [CheckTemporal.cat,List.length_append,ha u v,hb u v]

theorem Safe.next (h : Safe N x A B p) (ha : Fixed A k) (hb : Fixed B k)
    (g : p → Safe N x C D q) : Safe N x (cat A C) (cat B D) (p ∧ q) := by
  constructor
  · intro t ht y
    unfold cat at *
    simp only [List.take_append,ha _ _,hb _ _] at ht ⊢
    by_cases small : t < k
    · simp only [Nat.sub_eq_zero_of_le small.le,Nat.sub_eq_zero_of_le (show t+1≤k by omega),
        List.take_zero,List.append_nil] at ht ⊢
      exact h.send t ht y
    · have hrecv (u : Fin n) (hu : u ∈ N) := ht u hu
      have ea (u v) : (A u v).take t = A u v := List.take_of_length_le ((ha u v).trans_le (by omega))
      have eb (u v) : (B u v).take t = B u v := List.take_of_length_le ((hb u v).trans_le (by omega))
      simp only [ea,eb] at hrecv
      have hin : Recv N x A B := fun u hu => List.append_inj_left (hrecv u hu) ((ha u x).trans (hb u x).symm)
      have tail := (g (h.done hin)).send (t-k)
        (fun u hu => List.append_inj_right (hrecv u hu) ((ha u x).trans (hb u x).symm)) y
      rw [h.send t (fun u hu => congrArg _ (hin u hu)) y,show t+1-k=t-k+1 by omega,tail]
  · intro r
    have both (u : Fin n) (hu : u ∈ N) := List.append_inj (r u hu) ((ha u x).trans (hb u x).symm)
    have f := h.done (fun u hu => (both u hu).1)
    exact ⟨f,(g f).done fun u hu => (both u hu).2⟩

def rounds (F : Nat → Lines n) : Nat → Lines n
  | 0 => fun _ _ => []
  | t+1 => cat (rounds F t) (F t)

theorem rounds_fixed {F : Nat → Lines n} (h : ∀ t, Fixed (F t) k) (j : Nat) :
    Fixed (rounds F j) (j*k) := by
  induction j with
  | zero => intro u v; simp [rounds]
  | succ j ih => rw [rounds,Nat.succ_mul]; exact ih.cat (h j)

def Prior (N : List (Fin n)) (x : Fin n) (F G : Nat → Lines n) (j : Nat) :=
  ∀ t, t < j → Recv N x (F t) (G t)

theorem rounds_safe {F G : Nat → Lines n} (hf : ∀ t, Fixed (F t) k)
    (hg : ∀ t, Fixed (G t) k)
    (causal : ∀ t, Prior N x F G t → ∀ y, F t x y = G t x y) (j : Nat) :
    Safe N x (rounds F j) (rounds G j) (Prior N x F G j) := by
  induction j with
  | zero => exact fixed_out (fun _ => rfl) (fun _ _ ht => (Nat.not_lt_zero _ ht).elim)
  | succ j ih =>
    rw [rounds,rounds]
    refine (ih.next (rounds_fixed hf j) (rounds_fixed hg j)
      (fun e => fixed_out (causal j e) (fun r => r))).weaken ?_
    rintro ⟨prev,last⟩ t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with lt|rfl
    · exact prev t lt
    · exact last

theorem slots_rounds (k : Nat) (words : Nat → Fin n → List Bits) (j : Nat) :
    (fun u _ : Fin n => DeliveryBudget.slots k (fun t => words t u) j) =
      rounds (fun t u _ => pad k (words t u)) j := by
  induction j with
  | zero => funext u v; simp [rounds,DeliveryBudget.slots]
  | succ j ih =>
    rw [rounds,←ih]; funext u v
    simp only [cat,DeliveryBudget.slots,List.range_succ,List.flatMap_append,List.flatMap_singleton]
end CheckTemporal
