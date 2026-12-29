import Choose

namespace ShortcutRAM
open Cmd E

variable {c : Config} {m s : Mem} {u v k : Nat}

def observed (c : Config) (m : Mem) (u v : Nat) :=
  if (need (lit u) (lit v)).eval c m = 0 then 0 else
    (price (lit u) (lit u) (lit v)).eval c m

def Bounded (c : Config) (m : Mem) : Prop :=
  ∀ i < c.n, ∀ j < c.n, observed c m i j ≤ c.n

theorem priceBound (h : Bounded c m) : PriceBound c m := by
  intro a _ b _ _ i hi j hj
  have ho := h i hi j hj
  unfold observed at ho
  unfold entryPrice
  dsimp only
  split
  · omega
  · rename_i hn
    rw [ite_eq_right hn] at ho
    split
    · exact ho
    have small (x y z t : E) : (cell x y z t).eval c m ≤ x.eval c m := by
      change word c (min (x.eval c m) ((y+z-t).eval c m)) ≤ _
      rw [word_eq]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_left _ _)
    exact Nat.le_trans (small _ _ _ _) ho

def peak (c : Config) (m : Mem) : Nat → Nat
 | 0 => 0
 | k+1 => max (peak c m k) (observed c m (k/c.n) (k%c.n))

theorem peak_le (h : Bounded c m) (k : Nat) (hk : k ≤ c.n*c.n) :
    peak c m k ≤ c.n := by
  induction k with
  | zero => rw [peak]; omega
  | succ k ih =>
    have hp : 0 < c.n := by
      by_cases hz : c.n = 0
      · simp [hz] at hk
      · omega
    rw [peak]
    exact Nat.max_le.mpr ⟨ih (by omega),h _ ((Nat.div_lt_iff_lt_mul hp).mpr hk) _ (Nat.mod_lt _ hp)⟩

theorem peak_index (_hu : u < c.n) (hv : v < c.n) :
    peak c m (u*c.n+v+1) = max (peak c m (u*c.n+v)) (observed c m u v) := by
  have hp : 0 < c.n := by omega
  rw [peak,Nat.mul_comm u c.n,Nat.mul_add_div hp,Nat.div_eq_of_lt hv,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hv]

def maxCell (i j : E) := guard (need i j) (put 7 (most (r 7) (price i i j)))
def maxScan := put 7 0 >>ₛ each 3 fun i => each 4 (maxCell i)

structure MaxState (c : Config) (m : Mem) (k : Nat) (s : Mem) : Prop where
  same : Tables m s
  reads : ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 7 → register s i = register m i
  value : register s 7 = peak c m k

theorem max_done (h : Room c) (hb : Bounded c m) :
    MaxState c m (c.n*c.n) (act c maxScan m) := by
  unfold maxScan
  rw [seq_act]
  apply grid h 3 4 (by decide) (by decide) (by decide) maxCell (MaxState c m)
  · have zero : (0:E).eval c m = 0 := h.fits (x:=0) (by omega)
    rw [put_act h (by decide),zero]
    exact ⟨(fixed _).put _ _ _,fun _ _ _ hn => get_other h (by decide) (Ne.symm hn),
      set_get h (by decide) (by omega)⟩
  · intro k t i x ht hi
    exact ⟨ht.same.put _ _ _,fun j a b d => (get_other h (by omega) (by omega : i ≠ j)).trans
      (ht.reads _ a b d),(get_other h (by omega) (by omega : i ≠ 7)).trans ht.value⟩
  intro i hi j hj t H h3 h4
  have a := reglit (m:=m) (c:=c) h (by decide) h3
  have b := reglit (m:=m) (c:=c) h (by decide) h4
  have hn : (need (r 3) (r 4)).eval c t = (need (lit i) (lit j)).eval c m :=
    at_eq H.same (by decide : 19%256 ≠ 0) (eqIx a b)
  have prev := peak_le hb _ (Nat.le_of_lt (packed hi hj))
  have cur := peak_le hb (i*c.n+j+1) (packed hi hj)
  unfold maxCell
  rw [guard_act,hn]
  split
  · rename_i hz
    refine ⟨⟨H.same,H.reads,?_⟩,h3⟩
    rw [peak_index hi hj,H.value,observed,ite_eq_left hz,Nat.max_zero]
  rename_i hp
  have hx : (most (r 7) (price (r 3) (r 3) (r 4))).eval c t = peak c m (i*c.n+j+1) := by
    change word c (max ((r 7).eval c t) ((price (r 3) (r 3) (r 4)).eval c t)) = _
    rw [reg_of h (by decide) H.value (h.fits (by omega)),eqPrice H.same a a b]
    have eq := peak_index (m:=m) hi hj
    rw [observed,ite_eq_right hp] at eq
    rw [← eq,h.fits (by omega : peak c m (i*c.n+j+1) ≤ _+4*c.n*c.n*c.n)]
  rw [put_act h (by decide),hx]
  exact ⟨⟨H.same.put _ _ _,fun k a b d => (get_other h (by decide) (Ne.symm d)).trans (H.reads _ a b d),
    set_get h (by decide) (by omega)⟩,(get_other h (by decide) (by decide)).trans h3⟩

def live (c : Config) (m : Mem) := word c (register m 2) < peak c m (c.n*c.n)
instance (c : Config) (m : Mem) : Decidable (live c m) := by unfold live; infer_instance

theorem stopped (h : Room c) (hb : Bounded c m) :
    let t := act c testStop m
    Tables m t ∧ register t 15 = register m 15 ∧ register t 2 = register m 2 ∧
    register t 7 = peak c m (c.n*c.n) ∧ register t 8 = if live c m then 1 else 0 := by
  let s := act c maxScan m
  have H : MaxState c m (c.n*c.n) s := max_done h hb
  have hp := peak_le hb _ (Nat.le_refl _)
  have hr := reg_of h (by decide) H.value (h.fits (by omega))
  have hr2 : cutoff.eval c s = word c (register m 2) := by
    rw [← H.reads 2 (by decide) (by decide) (by decide)]
    change word c (rd s 0 (word c 2)) = _
    rw [h.fits (by omega : 2 ≤ _+4*c.n*c.n*c.n)]; rfl
  have e : (cutoff <ₛ r 7).eval c s = if live c m then 1 else 0 := by
    change word c (if cutoff.eval c s < (r 7).eval c s then 1 else 0) = _
    rw [hr2,hr]
    unfold live
    exact h.fits (x:=if word c (register m 2) < peak c m (c.n*c.n) then 1 else 0) (by split <;> omega)
  have eq : act c testStop m = setReg c s 8 (if live c m then 1 else 0) := by
    rw [← e,← put_act h (by decide)]
    unfold s testStop maxScan
    simp only [seq_act]
    rfl
  dsimp only
  rw [eq]
  refine ⟨H.same.put _ _ _,?_,?_,?_,set_get h (by decide) (by split <;> omega)⟩
  · rw [get_other h (by decide) (by decide),H.reads 15 (by decide) (by decide) (by decide)]
  · rw [get_other h (by decide) (by decide),H.reads 2 (by decide) (by decide) (by decide)]
  · rw [get_other h (by decide) (by decide),H.value]

end ShortcutRAM
