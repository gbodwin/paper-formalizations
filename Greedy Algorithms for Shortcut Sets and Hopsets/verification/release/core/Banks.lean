import GreedyRAM

namespace ShortcutRAM
open Cmd E

def Room (c : Config) : Prop :=
  64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n < c.modulus

variable {c : Config} {m : Mem} {i j u v b a t x : Nat}

theorem Room.fits (h : Room c) (hx : x ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n) :
    word c x = x := by
  rw [word_eq,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx h)]

theorem packed {n : Nat} (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at this
  omega

theorem distinct {n : Nat} (hj : j < n) (hv : v < n) :
    i*n+j = u*n+v ↔ i = u ∧ j = v := by
  constructor
  · intro e
    have aux (p q : Nat) (h : p < q) : p*n+n ≤ q*n := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right n h
    rcases Nat.lt_trichotomy i u with h|h|h
    · have := aux i u h; omega
    · subst u; omega
    · have := aux u i h; omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem read_write (c : Config) (m : Mem) (b i x a j : Nat) :
    rd (wr c m b i x) a j =
      if b%256 = a%256 ∧ word c i = j then word c x else rd m a j := by
  simp [wr,rd,Std.HashMap.getD_insert]

theorem read_other (h : b%256 ≠ a%256) : rd (wr c m b i x) a j = rd m a j := by
  rw [read_write,ite_eq_right (fun hh => h hh.1)]

def register (m : Mem) (i : Nat) := rd m 0 i
def setReg (c : Config) (m : Mem) (i x : Nat) := wr c m 0 i x

theorem set_get (h : Room c) (hi : i ≤ 64) (hx : x ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n) :
    register (setReg c m i x) i = x := by
  unfold register setReg
  rw [read_write,h.fits (by omega : i ≤ _ + 4*c.n*c.n*c.n),h.fits hx,ite_eq_left ⟨rfl,rfl⟩]

theorem get_other (h : Room c) (hi : i ≤ 64) (hne : i ≠ j) :
    register (setReg c m i x) j = register m j := by
  unfold register setReg
  rw [read_write,h.fits (by omega : i ≤ _ + 4*c.n*c.n*c.n),ite_eq_right (fun hh => hne hh.2)]

theorem reg_eval (h : Room c) (hi : i ≤ 64)
    (hv : register m i ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n) :
    (r i).eval c m = register m i := by
  change word c (rd m 0 (word c i)) = _
  rw [h.fits (by omega : i ≤ _ + 4*c.n*c.n*c.n)]
  exact h.fits hv

def act (c : Config) (p : Cmd) (m : Mem) := (p.run c m).1

@[simp] theorem seq_act (c : Config) (p q : Cmd) (m : Mem) :
    act c (p >>ₛ q) m = act c q (act c p m) := by simp [act,Cmd.run]

theorem guard_act (c : Config) (e : E) (p : Cmd) (m : Mem) :
    act c (guard e p) m = if e.eval c m = 0 then m else act c p m := by
  simp only [act,Cmd.run]; split <;> rfl

theorem store_act (c : Config) (b : Nat) (a v : E) (m : Mem) :
    act c (store b a v) m = wr c m b (a.eval c m) (v.eval c m) := by simp [act,Cmd.run]

theorem put_act (h : Room c) (hi : i ≤ 64) (e : E) (m : Mem) :
    act c (put i e) m = setReg c m i (e.eval c m) := by
  unfold put
  rw [store_act,E.eval,h.fits (by omega : i ≤ _ + 4*c.n*c.n*c.n)]
  rfl

/-- Static frame rule, including the index register written by a loop. -/
def avoids (b : Nat) : Cmd → Bool
 | .store d _ _ => d%256 != b%256
 | .seq l q => avoids b l && avoids b q
 | .guard _ p => avoids b p
 | .loop _ _ _ p => b%256 != 0 && avoids b p

theorem frame (c : Config) (p : Cmd) (m : Mem) (h : avoids b p = true) (j : Nat) :
    rd (act c p m) b j = rd m b j := by
  induction p generalizing m with
  | store d a e =>
    rw [store_act]; exact read_other (by simpa [avoids] using h)
  | seq l q il iq =>
    simp only [avoids,Bool.and_eq_true] at h
    rw [seq_act,iq _ h.2,il _ h.1]
  | guard e p ih =>
    rw [guard_act]; split
    · rfl
    · exact ih _ h
  | loop reg f e p ih =>
    simp only [avoids,Bool.and_eq_true,bne_iff_ne] at h
    simp only [act,Cmd.run]
    generalize min (f*(c.n+1)) (e.eval c m) = k
    induction k with
    | zero => rfl
    | succ k ik =>
      simp only [times]
      rw [← show ∀ m, act c p m = (p.run c m).1 from fun _ => rfl,ih _ h.2,
        read_other (Ne.symm h.1),ik]

theorem each_inv (h : Room c) (reg : Nat) (body : E → Cmd) (P : Nat → Mem → Prop)
    (init : P 0 m) (step : ∀ i < c.n, ∀ s, P i s →
      P (i+1) (act c (body (r reg)) (setReg c s reg i))) :
    P c.n (act c (each reg body) m) := by
  simp only [each,doFor,N,act,Cmd.run,E.eval,h.fits (by omega : c.n ≤ _ + 4*c.n*c.n*c.n),Nat.one_mul,
    Nat.min_eq_right (Nat.le_succ _)]
  suffices ∀ k ≤ c.n, P k (times c reg ((body (r reg)).run c) m k).1 from this _ (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => init
  | succ k ih => exact fun hk => step k hk _ (ih (by omega))

/-- One invariant for a row-major scan. The row register is restored
by the outer loop and must be kept live by each cell. -/
theorem grid (h : Room c) (a b : Nat) (ha : a ≤ 64) (hb : b ≤ 64) (hne : b ≠ a)
    (body : E → E → Cmd) (P : Nat → Mem → Prop) (init : P 0 m)
    (reset : ∀ k s i x, P k s → (i=a ∨ i=b) → P k (setReg c s i x))
    (step : ∀ u < c.n, ∀ v < c.n, ∀ s, P (u*c.n+v) s →
      register s a = u → register s b = v →
      P (u*c.n+v+1) (act c (body (r a) (r b)) s) ∧
      register (act c (body (r a) (r b)) s) a = u) :
    P (c.n*c.n) (act c (each a fun y => each b (body y)) m) := by
  apply each_inv h a _ (fun i s => P (i*c.n) s) (by simpa using init)
  intro u hu s hs
  rw [Nat.succ_mul]
  apply And.left (b := register _ a = u)
  apply each_inv h b _ (fun j t => P (u*c.n+j) t ∧ register t a = u)
  · exact ⟨reset _ _ _ _ hs (.inl rfl),set_get h ha (by omega)⟩
  intro v hv t ht
  exact step u hu v hv _ (reset _ _ _ _ ht.1 (.inr rfl))
    ((get_other h hb hne).trans ht.2) (set_get h hb (by omega))

end ShortcutRAM
