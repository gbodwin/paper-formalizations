import IOBanks
namespace ShortcutRAM
open Cmd E

variable {c : Config} {m s : Mem} {i j u v a b x : Nat}

def Tables (m s : Mem) : Prop := ∀ d, d%256 ≠ 0 → ∀ j, rd s d j = rd m d j
theorem fixed (m : Mem) : Tables m m := fun _ _ _ => rfl
theorem Tables.put (h : Tables m s) (c : Config) (i x : Nat) : Tables m (setReg c s i x) :=
  fun _ hd _ => (read_other (Ne.symm hd)).trans (h _ hd _)

theorem ww (c : Config) (x : Nat) : word c (word c x) = word c x := by
  rw [word_eq,word_eq,Nat.mod_mod]

theorem eval_word (c : Config) (s : Mem) (e : E) :
    word c (e.eval c s) = e.eval c s := by rw [word_eq,Nat.mod_eq_of_lt (eval_fits _ _ _)]

theorem reg_of (h : Room c) (hi : i ≤ 64) (he : register s i = x) (hx : word c x = x) :
    (r i).eval c s = x := by
  change word c (rd s 0 (word c i)) = _
  rw [h.fits (by omega : i ≤ _+4*c.n*c.n*c.n),← show register s i = rd s 0 i from rfl,he,hx]

theorem evaladd (x y : E) : (x+y).eval c s = word c (x.eval c s + y.eval c s) := by
  change (E.bin .add x y).eval _ _ = _
  rw [E.eval]; rfl
theorem evalsub (x y : E) : (x-y).eval c s = word c (x.eval c s - y.eval c s) := by
  change (E.bin .sub x y).eval _ _ = _
  rw [E.eval]; rfl
theorem evalmul (x y : E) : (x*y).eval c s = word c (x.eval c s * y.eval c s) := by
  change (E.bin .mul x y).eval _ _ = _
  rw [E.eval]; rfl

theorem at_eq (h : Tables m s) {d : Nat} (hd : d%256 ≠ 0)
    {x y : E} (he : x.eval c s = y.eval c m) :
    (atWord d x).eval c s = (atWord d y).eval c m := by
  rw [E.eval,E.eval,he,h _ hd]

theorem eqIx {x y w z : E} (hx : x.eval c s = w.eval c m) (hy : y.eval c s = z.eval c m) :
    (ix x y).eval c s = (ix w z).eval c m := by
  simp only [ix,evaladd,hx,hy,N,E.eval]

theorem eqPrice (h : Tables m s) {x y z x' y' z' : E}
    (hx : x.eval c s = x'.eval c m) (hy : y.eval c s = y'.eval c m)
    (hz : z.eval c s = z'.eval c m) :
    (price x y z).eval c s = (price x' y' z').eval c m :=
  at_eq h (by decide : 20%256 ≠ 0) (eqIx (eqIx hx hy) hz)

theorem eqAllowed (h : Tables m s) {x y z x' y' z' : E}
    (hx : x.eval c s = x'.eval c m) (hy : y.eval c s = y'.eval c m)
    (hz : z.eval c s = z'.eval c m) :
    (allowed x y z).eval c s = (allowed x' y' z').eval c m := by
  have hy' : (color y).eval c s = (color y').eval c m := at_eq h (by decide : 10%256 ≠ 0) hy
  have hz' : (color z).eval c s = (color z').eval c m := at_eq h (by decide : 10%256 ≠ 0) hz
  have he : (need x z).eval c s = (need x' z').eval c m := at_eq h (by decide : 19%256 ≠ 0) (eqIx hx hz)
  simp only [allowed,evaladd,E.eval,he,hy',hz']

theorem eqShared (h : Tables m s) {y z y' z' : E}
    (hy : y.eval c s = y'.eval c m) (hz : z.eval c s = z'.eval c m) :
    (shared y z).eval c s = (shared y' z').eval c m := by
  have hy' : (color y).eval c s = (color y').eval c m := at_eq h (by decide : 10%256 ≠ 0) hy
  have hz' : (color z).eval c s = (color z').eval c m := at_eq h (by decide : 10%256 ≠ 0) hz
  simp only [shared,evalmul,E.eval,hy',hz']

/-- Demand price computed from immutable tables and literal original labels.
This is independent of all scratch registers. -/
def entryPrice (c : Config) (m : Mem) (u v i j : Nat) :=
  let old := price (.lit i) (.lit i) (.lit j)
  if (need (.lit i) (.lit j)).eval c m = 0 then 0 else
  if (allowed (.lit i) (.lit u) (.lit v)).eval c m = 0 then old.eval c m else
  (cell old (price (.lit i) (.lit i) (.lit u)) (price (.lit i) (.lit v) (.lit j))
    (shared (.lit u) (.lit v))).eval c m

def subtotal (c : Config) (m : Mem) (u v : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => subtotal c m u v k + entryPrice c m u v (k/c.n) (k%c.n)

def score (c : Config) (m : Mem) (u v : Nat) := subtotal c m u v (c.n*c.n)

def Eligible (c : Config) (m : Mem) (u v : Nat) : Prop :=
  u ≠ v ∧ word c (rd m 2 (u*c.n+v)) ≠ 0

def PriceBound (c : Config) (m : Mem) : Prop :=
  ∀ u < c.n, ∀ v < c.n, Eligible c m u v →
    ∀ i < c.n, ∀ j < c.n, entryPrice c m u v i j ≤ c.n

theorem sub_le (hc : PriceBound c m) (hu : u < c.n) (hv : v < c.n)
    (he : Eligible c m u v) (k : Nat) (hk : k ≤ c.n*c.n) :
    subtotal c m u v k ≤ k*c.n := by
  induction k with
  | zero => rw [subtotal]; omega
  | succ k ih =>
    have hp : 0 < c.n := by omega
    have := hc u hu v hv he (k/c.n) ((Nat.div_lt_iff_lt_mul hp).mpr hk) _ (Nat.mod_lt k hp)
    have := ih (by omega)
    rw [subtotal,Nat.succ_mul]
    omega

theorem reglit (h : Room c) (hi : i ≤ 64) (he : register s i = j) :
    (r i).eval c s = (lit j).eval c m := by
  change word c (rd s 0 (word c i)) = word c j
  rw [h.fits (by omega : i ≤ _+4*c.n*c.n*c.n),← show register s i = rd s 0 i from rfl,he]

def stepCost := guard (need (r 5) (r 6)) (contribution (r 5) (r 6) (r 3) (r 4))

structure Scratch (m s : Mem) : Prop where
  same : Tables m s
  regs : ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 10 → i ≠ 11 → register s i = register m i

theorem Scratch.set (hs : Scratch m s) (h : Room c) (i x : Nat)
    (hi : i = 5 ∨ i = 6 ∨ i = 10 ∨ i = 11) : Scratch m (setReg c s i x) :=
  ⟨hs.same.put _ _ _,fun j a b d e => (get_other h (by omega) (by omega : i ≠ j)).trans
    (hs.regs _ a b d e)⟩

def newValue (c : Config) (s : Mem) :=
  let t := act c (put 11 (price (r 5) (r 5) (r 6))) s
  act c (guard (allowed (r 5) (r 3) (r 4))
    (put 11 (cell (r 11) (price (r 5) (r 5) (r 3)) (price (r 5) (r 4) (r 6)) (shared (r 3) (r 4))))) t

theorem new_correct (h : Room c) (ht : Tables m s) (h3 : register s 3 = u)
    (h4 : register s 4 = v) (h5 : register s 5 = i) (h6 : register s 6 = j)
    (hne : (need (lit i) (lit j)).eval c m ≠ 0) :
    newValue c s = setReg c (setReg c s 11 ((price (lit i) (lit i) (lit j)).eval c m))
      11 (entryPrice c m u v i j) ∨
    newValue c s = setReg c s 11 (entryPrice c m u v i j) := by
  have oldEq := eqPrice ht (reglit (c:=c) (m:=m) h (by decide) h5)
    (reglit h (by decide) h5) (reglit h (by decide) h6)
  let old := price (lit i) (lit i) (lit j)
  let t := setReg c s 11 (old.eval c m)
  have a : (r 3).eval c t = (lit u).eval c m :=
    reglit h (by decide) ((get_other h (by decide) (by decide : 11 ≠ 3)).trans h3)
  have b : (r 4).eval c t = (lit v).eval c m :=
    reglit h (by decide) ((get_other h (by decide) (by decide : 11 ≠ 4)).trans h4)
  have d : (r 5).eval c t = (lit i).eval c m :=
    reglit h (by decide) ((get_other h (by decide) (by decide : 11 ≠ 5)).trans h5)
  have e : (r 6).eval c t = (lit j).eval c m :=
    reglit h (by decide) ((get_other h (by decide) (by decide : 11 ≠ 6)).trans h6)
  have g : (r 11).eval c t = old.eval c m := by
    change word c (rd t 0 (word c 11)) = _
    unfold t setReg
    rw [read_write,ite_eq_left ⟨rfl,rfl⟩,ww,eval_word]
  have ht' : Tables m t := ht.put _ _ _
  unfold newValue
  simp only [entryPrice,ite_eq_right hne,put_act h (by decide : 11 ≤ 64),oldEq,guard_act]
  rw [eqAllowed ht' d a b]
  split
  · exact .inr rfl
  left
  have heq : (cell (r 11) (price (r 5) (r 5) (r 3)) (price (r 5) (r 4) (r 6)) (shared (r 3) (r 4))).eval c t =
      (cell old (price (lit i) (lit i) (lit u)) (price (lit i) (lit v) (lit j))
        (shared (lit u) (lit v))).eval c m := by
    change word c (min ((r 11).eval c t) (word c (word c ((price (r 5) (r 5) (r 3)).eval c t +
      (price (r 5) (r 4) (r 6)).eval c t) - (shared (r 3) (r 4)).eval c t))) = _
    rw [g,eqPrice ht' d d a,eqPrice ht' d b e,eqShared ht' a b]
    rfl
  rw [heq]

theorem smallReg (h : Room c) (hi : i ≤ 64) :
    register (setReg c s i x) i = word c x := by
  unfold register setReg
  rw [read_write,h.fits (by omega : i ≤ _+4*c.n*c.n*c.n),ite_eq_left ⟨rfl,rfl⟩]

theorem score_step (h : Room c) (hs : Scratch m s) (h3 : register s 3 = u)
    (h4 : register s 4 = v) (h5 : register s 5 = i) (h6 : register s 6 = j)
    (h10 : register s 10 = a)
    (hbound : a + entryPrice c m u v i j ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n) :
    Scratch m (act c stepCost s) ∧ register (act c stepCost s) 5 = i ∧
    register (act c stepCost s) 10 = a + entryPrice c m u v i j := by
  have hn : (need (r 5) (r 6)).eval c s = (need (lit i) (lit j)).eval c m :=
    at_eq hs.same (by decide : 19%256 ≠ 0) (eqIx (reglit h (by decide) h5) (reglit h (by decide) h6))
  unfold stepCost
  rw [guard_act,hn]
  split
  · rename_i he
    exact ⟨hs,h5,by simp only [entryPrice,he,ite_true,Nat.add_zero,h10]⟩
  rename_i he
  have aux : Scratch m (newValue c s) ∧ register (newValue c s) 5 = i ∧
      register (newValue c s) 10 = a ∧ register (newValue c s) 11 = entryPrice c m u v i j := by
    have hprice : word c (entryPrice c m u v i j) = entryPrice c m u v i j := h.fits (by omega)
    rcases new_correct h hs.same h3 h4 h5 h6 he with eq|eq
    · rw [eq]
      refine ⟨(hs.set h _ _ (by decide)).set h _ _ (by decide),?_,?_,(smallReg h (by decide)).trans hprice⟩
      · rw [get_other h (by decide) (by decide),get_other h (by decide) (by decide),h5]
      · rw [get_other h (by decide) (by decide),get_other h (by decide) (by decide),h10]
    · rw [eq]
      refine ⟨hs.set h _ _ (by decide),?_,?_,(smallReg h (by decide)).trans hprice⟩
      · rw [get_other h (by decide) (by decide),h5]
      · rw [get_other h (by decide) (by decide),h10]
  let t := newValue c s
  let w := act c (put 10 (r 10+r 11)) t
  unfold contribution
  simp only [seq_act]
  change Scratch m w ∧ register w 5 = i ∧ register w 10 = _
  unfold w
  rw [put_act h (by decide),evaladd,reg_of h (by decide) aux.2.2.1 (h.fits (by omega)),
    reg_of h (by decide) aux.2.2.2 (h.fits (by omega)),h.fits hbound]
  exact ⟨aux.1.set h _ _ (by decide),(get_other h (by decide) (by decide)).trans aux.2.1,
    set_get h (by decide) hbound⟩

theorem cubic (c : Config) :
    c.n*c.n*c.n+1 ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
  rw [Nat.mul_assoc 4 c.n c.n,Nat.mul_assoc 4 (c.n*c.n) c.n]
  omega

def measure :=
  put 10 0 >>ₛ each 5 fun y => each 6 fun z =>
    guard (need y z) (contribution y z (r 3) (r 4))

theorem measured (h : Room c) (hc : PriceBound c m) (ht : Tables m s)
    (hu : u < c.n) (hv : v < c.n) (he : Eligible c m u v)
    (h3 : register s 3 = u) (h4 : register s 4 = v) :
    Scratch s (act c measure s) ∧ register (act c measure s) 10 = score c m u v := by
  unfold measure
  rw [seq_act]
  apply grid h 5 6 (by decide) (by decide) (by decide)
    (fun y z => guard (need y z) (contribution y z (r 3) (r 4)))
    (fun k t => Scratch s t ∧ register t 10 = subtotal c m u v k)
  · rw [put_act h (by decide)]
    have hs : Scratch s s := ⟨fixed _,fun _ _ _ _ _ => rfl⟩
    have hz : (0:E).eval c s = 0 := h.fits (x:=0) (by omega)
    rw [hz]
    exact ⟨hs.set h _ _ (by decide),set_get h (by decide) (by omega)⟩
  · intro k t i x ht hi
    exact ⟨ht.1.set h _ _ (by omega),(get_other h (by omega) (by omega : i ≠ 10)).trans ht.2⟩
  intro i hi j hj t H h5 h6
  have hp : 0 < c.n := by omega
  have plus : subtotal c m u v (i*c.n+j+1) = subtotal c m u v (i*c.n+j)+entryPrice c m u v i j := by
    rw [subtotal,Nat.mul_comm i c.n,Nat.mul_add_div hp,Nat.div_eq_of_lt hj,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have limit := sub_le hc hu hv he _ (packed hi hj)
  rw [plus] at limit
  have bound := Nat.mul_le_mul_right c.n (packed hi hj)
  have hu' := (H.1.regs 3 (by decide) (by decide) (by decide) (by decide)).trans h3
  have hv' := (H.1.regs 4 (by decide) (by decide) (by decide) (by decide)).trans h4
  have HH := score_step h H.1 hu' hv' h5 h6 H.2
  have prices (p q : Nat) : entryPrice c s u v p q = entryPrice c m u v p q := by
    have li (z : Nat) : (lit z).eval c s = (lit z).eval c m := by simp only [E.eval]
    have hn : (need (lit p) (lit q)).eval c s = (need (lit p) (lit q)).eval c m :=
      at_eq ht (by decide : 19%256 ≠ 0) (eqIx (li p) (li q))
    unfold entryPrice
    simp only [hn,eqAllowed ht (li p) (li u) (li v),cell,least,E.eval,evalsub,
      eqPrice ht (li p) (li p) (li q),eqPrice ht (li p) (li p) (li u),
      eqPrice ht (li p) (li v) (li q),eqShared ht (li u) (li v)]
  rw [prices] at HH
  have HH' := HH (Nat.le_trans limit (Nat.le_trans bound (Nat.le_trans (Nat.le_succ _) (cubic c))))
  exact ⟨⟨HH'.1,by rw [plus]; exact HH'.2.2⟩,HH'.2.1⟩

end ShortcutRAM
