import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log

/-!
Binary protocols for §3 of arXiv:2611.08978v1. Each internal node
knows the preceding transcript and inspects just one private input.
A leaf is public information. For general two-output protocols that
information consists of two local output functions.
-/

namespace ShortcutComm

inductive Protocol (A B R : Type) where
  | done (r : R)
  | alice (bit : A → Bool) (next : Bool → Protocol A B R)
  | bob (bit : B → Bool) (next : Bool → Protocol A B R)

namespace Protocol

variable {A B R S X Y : Type}

def out : Protocol A B R → A → B → R
  | .done r, _, _ => r
  | .alice bit next, a, b => (next (bit a)).out a b
  | .bob bit next, a, b => (next (bit b)).out a b

def cost : Protocol A B R → A → B → ℕ
  | .done _, _, _ => 0
  | .alice bit next, a, b => (next (bit a)).cost a b + 1
  | .bob bit next, a, b => (next (bit b)).cost a b + 1

@[simp] theorem out_done (r : R) (a : A) (b : B) :
    (done r).out a b = r := rfl

@[simp] theorem cost_done (r : R) (a : A) (b : B) :
    (done r).cost a b = 0 := rfl

/-- Continue using only the public result of the first protocol. -/
def bind : Protocol A B R → (R → Protocol A B S) → Protocol A B S
  | .done r, k => k r
  | .alice bit next, k => .alice bit fun z => (next z).bind k
  | .bob bit next, k => .bob bit fun z => (next z).bind k

@[simp] theorem out_bind (p : Protocol A B R) (k : R → Protocol A B S) (a : A) (b : B) :
    (p.bind k).out a b = (k (p.out a b)).out a b := by
  induction p with
  | done => rfl
  | alice _ _ ih | bob _ _ ih => simp only [bind, out, ih]

@[simp] theorem cost_bind (p : Protocol A B R) (k : R → Protocol A B S) (a : A) (b : B) :
    (p.bind k).cost a b = p.cost a b + (k (p.out a b)).cost a b := by
  induction p with
  | done => simp [bind]
  | alice _ _ ih | bob _ _ ih => simp only [bind, cost, out, ih, Nat.succ_add]

def map (p : Protocol A B R) (f : R → S) : Protocol A B S := p.bind (done ∘ f)

@[simp] theorem out_map (p : Protocol A B R) (f : R → S) (a : A) (b : B) :
    (p.map f).out a b = f (p.out a b) := by simp [map]

@[simp] theorem cost_map (p : Protocol A B R) (f : R → S) (a : A) (b : B) :
    (p.map f).cost a b = p.cost a b := by simp [map]

/-- Private preprocessing is separate for Alice and Bob. -/
def localize (f : X → A) (g : Y → B) : Protocol A B R → Protocol X Y R
  | .done r => done r
  | .alice bit next => alice (bit ∘ f) fun z => (next z).localize f g
  | .bob bit next => bob (bit ∘ g) fun z => (next z).localize f g

@[simp] theorem out_localize (p : Protocol A B R) (f : X → A) (g : Y → B) (x : X) (y : Y) :
    (p.localize f g).out x y = p.out (f x) (g y) := by
  induction p with
  | done => rfl
  | alice _ _ ih | bob _ _ ih => simp only [localize, out, Function.comp_apply, ih]

@[simp] theorem cost_localize (p : Protocol A B R) (f : X → A) (g : Y → B) (x : X) (y : Y) :
    (p.localize f g).cost x y = p.cost (f x) (g y) := by
  induction p with
  | done => rfl
  | alice _ _ ih | bob _ _ ih => simp only [localize, cost, Function.comp_apply, ih]

def swap : Protocol A B R → Protocol B A R
  | .done r => done r
  | .alice bit next => bob bit fun z => (next z).swap
  | .bob bit next => alice bit fun z => (next z).swap

@[simp] theorem out_swap (p : Protocol A B R) (a : A) (b : B) :
    p.swap.out b a = p.out a b := by
  induction p with
  | done => rfl
  | alice _ _ ih | bob _ _ ih => simp only [swap, out, ih]

@[simp] theorem cost_swap (p : Protocol A B R) (a : A) (b : B) :
    p.swap.cost b a = p.cost a b := by
  induction p with
  | done => rfl
  | alice _ _ ih | bob _ _ ih => simp only [swap, cost, ih]

/-- The wire alphabet is Boolean even for a structured message. -/
def sendBits : (w : ℕ) → (A → Fin w → Bool) → Protocol A B (Fin w → Bool)
  | 0, _ => .done Fin.elim0
  | w + 1, f => .alice (fun a => f a 0) fun z =>
      (sendBits w (fun a => Fin.tail (f a))).map (fun v => Fin.cons z v)

@[simp] theorem out_sendBits (w : ℕ) (f : A → Fin w → Bool) (a : A) (b : B) :
    (sendBits w f).out a b = f a := by
  induction w with
  | zero => funext i; exact Fin.elim0 i
  | succ w ih =>
    rw [sendBits, out, out_map, ih]
    exact Fin.cons_self_tail (f a)

@[simp] theorem cost_sendBits (w : ℕ) (f : A → Fin w → Bool) (a : A) (b : B) :
    (sendBits w f).cost a b = w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [sendBits, cost, cost_map, ih]

def width (R : Type) [Fintype R] : ℕ := Nat.clog 2 (Fintype.card R)

noncomputable def code (R : Type) [Fintype R] : R ↪ (Fin (width R) → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_pi_const, Fintype.card_bool]
    exact Nat.le_pow_clog (by decide) _))

noncomputable def send [Fintype R] [Nonempty R] (f : A → R) : Protocol A B R :=
  (sendBits (width R) (fun a => code R (f a))).map (Function.invFun (code R))

@[simp] theorem out_send [Fintype R] [Nonempty R] (f : A → R) (a : A) (b : B) :
    (send f).out a b = f a := by
  rw [send, out_map, out_sendBits]
  exact Function.leftInverse_invFun (code R).injective _

@[simp] theorem cost_send [Fintype R] [Nonempty R] (f : A → R) (a : A) (b : B) :
    (send f).cost a b = width R := by rw [send, cost_map, cost_sendBits]

noncomputable def exchange [Fintype R] [Nonempty R] (f : A → R) (g : B → R) :
    Protocol A B (R × R) :=
  (send f).bind fun x => (send g).swap.map fun y => (x, y)

@[simp] theorem out_exchange [Fintype R] [Nonempty R] (f : A → R) (g : B → R)
    (a : A) (b : B) : (exchange f g).out a b = (f a, g b) := by simp [exchange]

@[simp] theorem cost_exchange [Fintype R] [Nonempty R] (f : A → R) (g : B → R)
    (a : A) (b : B) : (exchange f g).cost a b = 2 * width R := by
  simp [exchange, Nat.two_mul]

/-- The stop symbol is included in the size of the alphabet. -/
theorem edge_width (V : Type) [Fintype V] :
    width (Option (V × V)) ≤ 2 * Nat.clog 2 (Fintype.card V + 1) := by
  rw [width, Fintype.card_option, Fintype.card_prod, Nat.clog_le_iff_le_pow (by decide),
    Nat.two_mul, Nat.pow_add]
  have h := Nat.le_pow_clog (b := 2) (by decide) (Fintype.card V + 1)
  refine le_trans ?_ (Nat.mul_le_mul h h)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

end Protocol

/-- General protocols may compute different outputs at the same leaf. -/
abbrev LocalProtocol (A B H : Type) := Protocol A B ((A → H) × (B → H))

def answers {A B H : Type} (p : LocalProtocol A B H) (a : A) (b : B) : H × H :=
  ((p.out a b).1 a, (p.out a b).2 b)

def common {A B H : Type} (p : Protocol A B H) : LocalProtocol A B H :=
  p.map fun h => (fun _ => h, fun _ => h)

@[simp] theorem answers_common {A B H : Type} (p : Protocol A B H) (a : A) (b : B) :
    answers (common p) a b = (p.out a b, p.out a b) := by simp [answers, common]

@[simp] theorem cost_common {A B H : Type} (p : Protocol A B H) (a : A) (b : B) :
    (common p).cost a b = p.cost a b := by simp [common]

end ShortcutComm
