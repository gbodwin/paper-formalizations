import Oracle.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V A B : Type} {k l : ℕ} {G : SimpleGraph V}

/-- Finite randomized oracle programs. A draw is uniform, fresh and free. -/
inductive Program (V A : Type) : ℕ → Type
  | ret {k : ℕ} (a : A) : Program V A k
  | ask {k : ℕ} (x y z : V) (yes no : Program V A k) : Program V A (k+1)
  | draw {k : ℕ} (s : Finset V) (h : s.Nonempty) (f : V → Program V A k) : Program V A k

namespace Program
def E (G : SimpleGraph V) (pay : A → ℚ) : {k : ℕ} → Program V A k → ℚ
  | _, .ret a => pay a
  | _, .ask x y z t u => if Bet G x y z then t.E G pay else u.E G pay
  | _, .draw s _ f => (∑ i ∈ s, (f i).E G pay) / s.card

def pad (m : ℕ) : {n : ℕ} → Program V B n → Program V B (m+n)
    | _, .ret a => .ret a
    | _, .ask x y z t u => .ask x y z (pad m t) (pad m u)
    | _, .draw s h g => .draw s h fun i => pad m (g i)

def bind (f : A → Program V B l) : {k : ℕ} → Program V A k → Program V B (l+k)
  | n, .ret a => Nat.add_comm n l ▸ pad n (f a)
  | _, .ask x y z t u => .ask x y z (t.bind f) (u.bind f)
  | _, .draw s h g => .draw s h fun i => (g i).bind f

@[simp] theorem E_pad (p : Program V A k) (m : ℕ) (f : A → ℚ) :
    (p.pad m).E G f = p.E G f := by
  induction p <;> simp_all [pad,E]

@[simp] theorem E_bind (p : Program V A k) (f : A → Program V B l) (g : B → ℚ) :
    (p.bind f).E G g = p.E G (fun x => (f x).E G g) := by
  induction p with
  | @ret n x =>
    simp only [bind,E]
    generalize_proofs h
    generalize l+n = m at h ⊢
    subst m
    simp
  | ask => simp_all [bind,E]
  | draw => simp_all [bind,E]

theorem mono (p : Program V A k) {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    p.E G f ≤ p.E G g := by
  induction p with
  | ret a => exact h a
  | ask x y z t u it iu => simp only [E]; split <;> assumption
  | draw s ne t ih => exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => ih a) (by positivity)

@[simp] theorem const (p : Program V A k) (c : ℚ) : p.E G (fun _ => c) = c := by
  induction p with
  | ret => rfl
  | ask => simp_all [E]
  | draw s ne t ih =>
    have h : (s.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
    simp [E,ih,sum_const,nsmul_eq_mul,h]

theorem lin (p : Program V A k) (a b : ℚ) (f g : A → ℚ) :
    p.E G (fun x => a*f x+b*g x) = a*p.E G f + b*p.E G g := by
  induction p with
  | ret => rfl
  | ask => simp_all [E]; split <;> rfl
  | draw s ne t ih =>
    simp only [E,ih,sum_add_distrib,← mul_sum]
    ring

end Program
def bit (p : Prop) : ℚ := if p then 1 else 0
theorem bit₀ (p) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit₁ (p) : bit p ≤ 1 := by unfold bit; split <;> norm_num

def Solves (P : SimpleGraph V → Prop) (R : SimpleGraph V → A → Prop) (k : ℕ) (e : ℚ) :=
  ∃ t : Program V A k, ∀ G, P G → t.E G (fun a => bit (¬R G a)) ≤ e

variable {P : SimpleGraph V → Prop} {R : SimpleGraph V → A → Prop}
  {S : SimpleGraph V → B → Prop} {e d : ℚ}

theorem Solves.next [Nonempty B] (q : Solves P R k e) (hd : 0 ≤ d)
    (f : ∀ a, (∃ G, P G ∧ R G a) → Solves (fun H => P H ∧ R H a) S l d) :
    Solves P S (l+k) (d+e) := by
  obtain ⟨t,ht⟩ := q
  have each (a) : Solves (fun H => P H ∧ R H a) S l d := by
    by_cases h : ∃ G, P G ∧ R G a
    · exact f a h
    · exact ⟨.ret (Classical.arbitrary B),fun H p => (h ⟨H,p⟩).elim⟩
  choose u hu using each
  refine ⟨t.bind u,fun G p => ?_⟩
  rw [Program.E_bind]
  apply le_trans (b := t.E G (fun a => 1*d + 1*bit (¬R G a)))
  · apply Program.mono
    intro a
    by_cases h : R G a
    · simpa [h,bit] using hu a G ⟨p,h⟩
    · have l : (u a).E G (fun b => bit (¬S G b)) ≤ (u a).E G (fun _ => 1) :=
        (u a).mono fun _ => bit₁ _
      simp only [Program.const] at l
      simp [bit,h] at l ⊢
      linarith
  · rw [Program.lin,Program.const,one_mul,one_mul]
    exact add_le_add_right (ht G p) _


theorem Solves.weaken (h : Solves P R k e) (a : k ≤ l) (b : e ≤ d) : Solves P R l d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm]
  obtain ⟨t,ht⟩ := h
  exact ⟨t.pad m,fun G p => by rw [Program.E_pad]; exact (ht G p).trans b⟩

theorem Solves.restrict {Q : SimpleGraph V → Prop} (h : Solves P R k e) (i : ∀ G, Q G → P G) :
    Solves Q R k e := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun G p => ht G (i G p)⟩

theorem Solves.post (q : Solves P R k e) (f : A → B)
    (h : ∀ G, P G → ∀ a, R G a → S G (f a)) : Solves P S k e := by
  obtain ⟨t,ht⟩ := q
  rw [← zero_add k]
  refine ⟨t.bind (fun a => .ret (k := 0) (f a)),fun G p => ?_⟩
  rw [Program.E_bind]
  apply le_trans _ (ht G p)
  apply Program.mono
  intro a
  by_cases r : R G a
  · simp [Program.E,bit,h G p a r,r]
  · exact (bit₁ _).trans (by simp [bit,r])

def Tree.prog : {k : ℕ} → Tree V A k → Program V A k
  | _, .done a => .ret a
  | _, .ask x y z t u => .ask x y z t.prog u.prog

theorem Tree.exactE (t : Tree V A k) (pay : A → ℚ) : t.prog.E G pay = pay (t.run G) := by
  induction t <;> simp_all [prog,Program.E,Tree.run]
  split <;> rfl

theorem Learns.solve {f : SimpleGraph V → A} (q : Learns P f k)
    (h : ∀ G, P G → R G (f G)) : Solves P R k 0 := by
  obtain ⟨t,ht⟩ := q
  exact ⟨t.prog,fun G p => by rw [Tree.exactE,ht G p]; simp [bit,h G p]⟩

theorem Program.addE (t : Program V A k) (f g : A → ℚ) :
    t.E G (fun x => f x + g x) = t.E G f + t.E G g := by
  simpa using t.lin (G := G) 1 1 f g

theorem Program.scale (t : Program V A k) (r : ℚ) (f : A → ℚ) :
    t.E G (fun x => r*f x) = r*t.E G f := by
  simpa using t.lin (G := G) r 0 f f

end
end Oracle
