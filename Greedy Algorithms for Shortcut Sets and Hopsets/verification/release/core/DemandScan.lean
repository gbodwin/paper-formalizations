import Prepared
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m : Mem} {s d j : Nat}

def slots (c : Config) := register (start c) 1
def size (c : Config) (d : Nat) := word c (rd (start c) 11 d)
def item (c : Config) (d j : Nat) := word c (rd (start c) 12 (d*c.n+j))

structure RangeOK (c : Config) : Prop where
  width : slots c ≤ c.n
  lens : ∀ d < slots c, size c d ≤ c.n
  labels : ∀ d < slots c, ∀ j < size c d, item c d j < c.n

def priorFree (c : Config) (s d j : Nat) :=
  ∀ z < j, ¬mark c (start c) s (item c d z)

def earliest (c : Config) (s d j : Nat) :=
  priorFree c s d j ∧ mark c (start c) s (item c d j)

def contributes (c : Config) (s d j b : Nat) :=
  ∃ z < j, earliest c s d z ∧ item c d z = b

theorem more (c : Config) (s d j b : Nat) :
    contributes c s d (j+1) b ↔ contributes c s d j b ∨ earliest c s d j ∧ item c d j = b := by
  constructor
  · rintro ⟨z,hz,hh⟩
    by_cases e : z = j
    · subst z; exact .inr hh
    exact .inl ⟨z,by omega,hh⟩
  · rintro (⟨z,hz,hh⟩|hh)
    · exact ⟨z,by omega,hh⟩
    exact ⟨j,by omega,hh⟩

def Static (c : Config) (m : Mem) :=
  register m 1 = slots c ∧ ∀ b, (b=2 ∨ b=11 ∨ b=12) → ∀ z, rd m b z = rd (start c) b z

theorem Static.reg (h : Room c) (p : Static c m) {i : Nat} (hi : i ≤ 64) (hne : i ≠ 1)
    (z : Nat) : Static c (setReg c m i z) := by
  refine ⟨(get_other h hi hne).trans p.1,fun b hb j => ?_⟩
  exact (read_other (by rcases hb with rfl|rfl|rfl <;> decide : 0%256 ≠ b%256)).trans (p.2 b hb j)

theorem Static.act (h : Room c) (p : Static c m) (f : Cmd) (cl : clear 1 f = true)
    (safe : ∀ b, (b=2 ∨ b=11 ∨ b=12) → avoids b f = true) : Static c (ShortcutRAM.act c f m) :=
  ⟨(reg_fixed h _ _ cl).trans p.1,fun b hb i => (frame _ _ _ (safe b hb) i).trans (p.2 b hb i)⟩

theorem bounded_loop (c : Config) (reg : Nat) (bound : E) {n : Nat}
    (he : bound.eval c m = n) (hn : n ≤ c.n)
    (body : E → Cmd) (P : Nat → Mem → Prop) (init : P 0 m)
    (step : ∀ i < n, ∀ t, P i t → P (i+1) (act c (body (r reg)) (setReg c t reg i))) :
    P n (act c (doFor reg 1 bound body) m) := by
  simp only [doFor,act,Cmd.run,he,Nat.one_mul,Nat.min_eq_right (by omega : n ≤ c.n+1)]
  suffices ∀ k ≤ n, P k (times c reg ((body (r reg)).run c) m k).1 from this _ (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => init
  | succ k ih => exact fun hk => step k hk _ (ih (by omega))

def visit (x y z : E) :=
  let v := vertex y z
  guard (r 5 * reach x v) (store 19 (ix x v) 1 >>ₛ put 5 0)
def oneChain (x y : E) := put 5 1 >>ₛ doFor 6 1 (len y) (visit x y)
def oneSource (x : E) := doFor 4 1 width (oneChain x)

structure Progress (c : Config) (s d j : Nat) (m : Mem) : Prop where
  fixed : Static c m
  src : register m 3 = s
  chain : register m 4 = d
  flag : register m 5 ≤ 1
  free : register m 5 = 1 ↔ priorFree c s d j

theorem Progress.reg (h : Room c) (P : Progress c s d j m) :
    Progress c s d j (setReg c m 6 j) := by
  refine ⟨P.fixed.reg h (by decide) (by decide) j,(get_other h (by decide) (by decide)).trans P.src,
    (get_other h (by decide) (by decide)).trans P.chain,?_,?_⟩
  · rw [get_other h (by decide) (by decide)]; exact P.flag
  · rw [get_other h (by decide) (by decide)]; exact P.free

theorem visit_eq (h : Room c) (R : RangeOK c) (hs : s < c.n) (hd : d < slots c)
    (hj : j < size c d) (P : Progress c s d j m) (ej : register m 6 = j) :
    let w := act c (visit (r 3) (r 4) (r 6)) m
    Progress c s d (j+1) w ∧ ∀ a < c.n, ∀ b < c.n,
      Important c w a b ↔ Important c m a b ∨ a = s ∧ earliest c s d j ∧ item c d j = b := by
  intro w
  have hv := R.labels d hd j hj
  have hd' := Nat.lt_of_lt_of_le hd R.width
  have hj' := Nat.lt_of_lt_of_le hj (R.lens _ hd)
  have es := small h hs (by decide) P.src
  have ed := small h hd' (by decide) P.chain
  have ev : (vertex (r 4) (r 6)).eval c m = item c d j := by
    rw [vertex,E.eval,eval_index h hd' hj' ed (small h hj' (by decide) ej),
      P.fixed.2 12 (by decide)]
    rfl
  have ef := P.flag
  have eq : (r 5 * reach (r 3) (vertex (r 4) (r 6))).eval c m ≠ 0 ↔ earliest c s d j := by
    rw [evalmul,reg_eval h (by decide) (by omega),reach,E.eval,eval_index h hs hv es ev,
      P.fixed.2 2 (by decide),earliest,← P.free]
    unfold mark
    rcases Nat.eq_zero_or_pos (register m 5) with z|z
    · simp [z,h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)]
    · have o : register m 5 = 1 := by omega
      simp [o,ww]
  have st : Static c w := P.fixed.act h _ (by decide) (by
    intro b hb; rcases hb with rfl|rfl|rfl <;> decide)
  have sx : register w 3 = s := (reg_fixed h _ _ (by decide)).trans P.src
  have sy : register w 4 = d := (reg_fixed h _ _ (by decide)).trans P.chain
  have next : priorFree c s d (j+1) ↔ priorFree c s d j ∧ ¬mark c (start c) s (item c d j) := by
    refine ⟨fun f => ⟨fun _ hz => f _ (by omega),f j (by omega)⟩,?_⟩
    intro f z hz
    by_cases e : z=j
    · subst z; exact f.2
    exact f.1 z (by omega)
  suffices pair : (register w 5 ≤ 1 ∧ (register w 5 = 1 ↔ priorFree c s d (j+1))) ∧
      ∀ a < c.n, ∀ b < c.n, Important c w a b ↔ Important c m a b ∨ a = s ∧ earliest c s d j ∧ item c d j = b from
    ⟨⟨st,sx,sy,pair.1.1,pair.1.2⟩,pair.2⟩
  constructor
  · unfold w
    rw [visit,guard_act]
    split
    · rename_i z
      have no : ¬earliest c s d j := fun e => eq.mpr e z
      exact ⟨ef,by rw [P.free,next]; unfold earliest at no; grind⟩
    rename_i nz
    have yes := eq.mp nz
    rw [seq_act,put_act h (by decide)]
    have zero (t : Mem) : (0:E).eval c t = 0 := h.fits (x:=0) (by omega)
    rw [zero,set_get h (by decide) (by omega),next]
    simp [yes.2]
  · intro a ha b hb
    unfold w
    rw [visit,guard_act]
    split
    · rename_i z
      have no : ¬earliest c s d j := fun e => eq.mpr e z
      simp [no]
    rename_i nz
    have yes := eq.mp nz
    unfold Important
    rw [seq_act,frame _ _ _ (by decide),store_act,eval_index h hs hv es ev,read_write,h.fits (addr_le hs hv)]
    have one (t : Mem) : (1:E).eval c t = 1 := h.fits (x:=1) (by omega)
    rw [one,h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]
    simp only [distinct hv hb,yes,true_and]
    split
    · rw [h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]; omega
    · grind
end ShortcutRAM.Pre
