import Pivots
namespace ShortcutRAM.Pre
open E Cmd Cache
open scoped Classical
variable {c : Config} {m : Mem} {i j k u v : Nat}

noncomputable def num (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => if P k then num P k + 1 else num P k

theorem num_le (P : Nat → Prop) (n : Nat) : num P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [num]; split <;> omega

theorem num_mono {P Q : Nat → Prop} (n : Nat) (sub : ∀ x < n, P x → Q x) :
    num P n ≤ num Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun x hx => sub x (by omega))
    have h := sub n (by omega)
    rw [num,num]; grind

theorem num_strict {P Q : Nat → Prop} {n x : Nat} (sub : ∀ y < n, P y → Q y)
    (hx : x < n) (no : ¬P x) (yes : Q x) : num P n < num Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have le := num_mono n (P:=P) (Q:=Q) (fun y hy => sub y (by omega))
    by_cases e : x = n
    · subst x; rw [num,num,ite_eq_left yes,ite_eq_right no]; omega
    have := ih (fun y hy => sub y (by omega)) (by omega)
    have h := sub n (by omega)
    rw [num,num]; grind

noncomputable def count (c : Config) (i : Nat) := num (fun x => W c c.n x i) c.n
def earlier (c : Config) (a b : Nat) :=
  count c a < count c b ∨ count c a = count c b ∧ a < b
noncomputable def pos (c : Config) (i : Nat) := num (fun x => earlier c x i) c.n

theorem pos_lt (hi : i < c.n) : pos c i < c.n := by
  refine Nat.lt_of_lt_of_le (num_strict (Q:=fun _ => True) (fun _ _ _ => trivial) hi ?_ trivial)
    (num_le _ _)
  simp [earlier]

theorem order_lt (hi : i < c.n) (he : earlier c i j) : pos c i < pos c j := by
  apply num_strict _ hi _ he
  · intro a _ h
    unfold earlier at *; omega
  · simp [earlier]

theorem inj (hi : i < c.n) (hj : j < c.n) (e : pos c i = pos c j) : i = j := by
  have no : ¬earlier c i j := fun a => Nat.ne_of_lt (order_lt hi a) e
  have no' : ¬earlier c j i := fun a => Nat.ne_of_lt (order_lt hj a) e.symm
  unfold earlier at *; omega

theorem W_refl (c : Config) (k i : Nat) : W c k i i := by
  induction k with
  | zero => exact .inl rfl
  | succ _ ih => exact Or.inl ih

theorem W_trans {a b d : Nat} (hk : b < k) (hab : W c k a b) (hbd : W c k b d) :
    W c k a d := by
  induction k generalizing a b d with
  | zero => omega
  | succ k ih =>
    rw [W] at hab hbd ⊢
    by_cases e : b = k
    · subst b
      exact .inr ⟨hab.elim id (fun z => z.1),hbd.elim id (fun z => z.2)⟩
    have lt : b < k := by omega
    rcases hab with h|⟨x,y⟩ <;> rcases hbd with g|⟨z,w⟩
    · exact .inl (ih lt h g)
    · exact .inr ⟨ih lt h z,w⟩
    · exact .inr ⟨x,ih lt y g⟩
    · exact .inr ⟨x,w⟩

theorem ordered (hi : i < c.n) (hj : j < c.n) (h : W c c.n i j) (no : ¬W c c.n j i) :
    pos c i < pos c j :=
  order_lt hi (.inl (num_strict (fun _ _ ha => W_trans hi ha h) hj no (W_refl c c.n j)))

def aTest (x y : E) := guard (reach y x) (up 6)
def bTest (x y : E) :=
  guard (atWord 4 y <ₛ atWord 4 x) (up 6) >>ₛ
  guard ((atWord 4 y =ₛ atWord 4 x)*(y <ₛ x)) (up 6)
def scan (f : E → E → Cmd) (x : E) := put 6 0 >>ₛ each 4 (f x)
def counts := each 3 fun i => scan aTest i >>ₛ store 4 i (r 6)
def orderTable := each 3 fun i => scan bTest i >>ₛ store 3 (r 6) i

def Ticks (c : Config) (m : Mem) (i : Nat) (p : Cmd) (P : Nat → Prop) :=
  ∀ j < c.n, ∀ t, Tables m t → register t 3 = i → register t 4 = j →
    register t 6 = num P j → register (act c p t) 6 = num P (j+1)

theorem tick (h : Room c) (hk : k ≤ c.n) (e : register m 6 = k) :
    register (act c (up 6) m) 6 = k+1 := by
  rw [up,put_act h (by decide),evaladd,reg_eval h (by decide) (by omega),e]
  change register (setReg c m 6 (word c (k+word c 1))) 6 = _
  rw [h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),h.fits (by omega : k+1 ≤ _+4*c.n*c.n*c.n)]
  exact set_get h (by decide) (by omega)

theorem scan_eq (h : Room c) (ei : register m 3 = i)
    (f : E → E → Cmd) (P : Nat → Prop) (step : Ticks c m i (f (r 3) (r 4)) P)
    (cl : clear 3 (f (r 3) (r 4)) = true)
    (safe : ∀ d, d%256 ≠ 0 → avoids d (f (r 3) (r 4)) = true) :
    register (act c (scan f (r 3)) m) 6 = num P c.n := by
  rw [scan,seq_act,put_act h (by decide)]
  apply And.left (b := register _ 3 = i ∧ Tables m _)
  apply each_inv h 4 _ (fun j s => register s 6 = num P j ∧ register s 3 = i ∧ Tables m s)
  · have z : (0:E).eval c m = 0 := h.fits (x:=0) (by omega)
    rw [z]
    exact ⟨set_get h (by decide) (by omega),(get_other h (by decide) (by decide)).trans ei,
      (fixed _).put _ _ _⟩
  intro j hj s hs
  have tab := hs.2.2.put c 4 j
  have e3 : register (setReg c s 4 j) 3 = i := (get_other h (by decide) (by decide)).trans hs.2.1
  exact ⟨step j hj _ tab e3 (set_small h hj _ (by decide))
      ((get_other h (by decide) (by decide)).trans hs.1),
    (reg_fixed h _ _ cl).trans e3,fun d hd z => (frame _ _ _ (safe d hd) z).trans (tab d hd z)⟩

end ShortcutRAM.Pre
