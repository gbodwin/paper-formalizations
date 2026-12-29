import Banks

namespace ShortcutRAM

variable {c : Config} {m : Mem} {i u v : Nat}

theorem addr_le (hu : u < c.n) (hv : v < c.n) :
    u*c.n+v ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
  have := packed hu hv
  rw [Nat.mul_assoc 4 c.n c.n]
  omega

def present (c : Config) (k u v : Nat) : Prop :=
  u ≠ v ∧ ∃ i < k, c.input[i]?.getD (0,0) = (u,v)

/-- Self records are ignored and repetitions do not affect the bit. -/
theorem loaded (h : Room c) (ok : ∀ p ∈ c.input, p.1 < c.n ∧ p.2 < c.n)
    (hu : u < c.n) (hv : v < c.n) (k : Nat) (hk : k ≤ c.input.size) :
    rd (load c k).1 1 (u*c.n+v) = 1 ↔ present c k u v := by
  induction k with
  | zero => simp [load,rd,present]
  | succ k ih =>
    have iff : present c (k+1) u v ↔ present c k u v ∨
        u ≠ v ∧ c.input[k]?.getD (0,0) = (u,v) := by
      unfold present
      constructor
      · rintro ⟨hne,i,hi,he⟩
        by_cases hl : i < k
        · exact .inl ⟨hne,i,hl,he⟩
        · have : i = k := by omega
          subst i; exact .inr ⟨hne,he⟩
      · rintro (⟨hne,i,hi,he⟩|⟨hne,he⟩)
        · exact ⟨hne,i,by omega,he⟩
        · exact ⟨hne,k,by omega,he⟩
    rw [iff,← ih (by omega)]
    have hb : (c.input[k]?.getD (0,0)).1 < c.n ∧ (c.input[k]?.getD (0,0)).2 < c.n := by
      rw [Array.getElem?_eq_getElem hk]
      exact ok _ (Array.getElem_mem hk)
    simp only [load]
    generalize c.input[k]?.getD (0,0) = p at hb ⊢
    obtain ⟨a,b⟩ := p
    dsimp only at hb ⊢
    split
    · rename_i e
      simp only [Prod.mk.injEq]
      omega
    · rename_i e
      rw [read_write,h.fits (addr_le hb.1 hb.2),h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]
      simp only [distinct hb.2 hv]
      simp only [Prod.mk.injEq]
      by_cases ha : a = u <;> by_cases hb : b = v <;> simp [ha,hb] at * <;> omega

theorem eval_index (h : Room c) (hu : u < c.n) (hv : v < c.n)
    {a b : E} (ha : a.eval c m = u) (hb : b.eval c m = v) :
    (ix a b).eval c m = u*c.n+v := by
  change word c (word c (a.eval c m * word c c.n) + b.eval c m) = _
  have := addr_le hu hv
  rw [ha,hb,h.fits (by omega : c.n ≤ _+4*c.n*c.n*c.n),
    h.fits (by omega : u*c.n ≤ _+4*c.n*c.n*c.n),h.fits this]

def selected (c : Config) (m : Mem) (k : Nat) := word c (rd m 13 k) ≠ 0

def tally (c : Config) (m : Mem) : Nat → Nat
  | 0 => 0
  | k+1 => tally c m k + if word c (rd m 13 k) = 0 then 0 else 1

theorem tally_le (c : Config) (m : Mem) (i : Nat) : tally c m i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [tally]; split <;> omega

theorem tally_mono (c : Config) (m : Mem) {i j : Nat} (h : i ≤ j) :
    tally c m i ≤ tally c m j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tally]; omega

theorem tally_lt (h : selected c m i) :
    tally c m i < tally c m (i+1) := by rw [tally,ite_eq_right h]; omega

def PairAt (s : Mem) (k u v : Nat) : Prop :=
  rd s 24 (2*k+1) = u ∧ rd s 24 (2*k+2) = v

structure Tape (c : Config) (m : Mem) (k : Nat) (s : Mem) : Prop where
  same : ∀ j, rd s 13 j = rd m 13 j
  count : register s 16 = tally c m k
  pairs : ∀ u < c.n, ∀ v < c.n, u*c.n+v < k → selected c m (u*c.n+v) →
    PairAt s (tally c m (u*c.n+v)) u v

def body (a b : E) :=
  Cmd.guard (chosen a b) (
    Cmd.store 24 (2*r 16+1) a >>ₛ Cmd.store 24 (2*r 16+2) b >>ₛ up 16)

theorem emit_word (h : Room c) (hu : u < c.n) (hv : v < c.n) (s : Mem)
    (h3 : register s 3 = u) (h4 : register s 4 = v)
    (ht : Tape c m (u*c.n+v) s) :
    let k := tally c m (u*c.n+v)
    act c (body (r 3) (r 4)) s =
      if word c (rd m 13 (u*c.n+v)) = 0 then s else
      setReg c (wr c (wr c s 24 (2*k+1) u) 24 (2*k+2) v) 16 (k+1) := by
  intro k
  have hl : k ≤ c.n*c.n := Nat.le_trans (tally_le _ _ _) (Nat.le_of_lt (packed hu hv))
  have hmax : 2*k+2 ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
    rw [Nat.mul_assoc 4 c.n c.n]; omega
  have e3 : (r 3).eval c s = u := (reg_eval h (by decide) (by omega)).trans h3
  have e4 : (r 4).eval c s = v := (reg_eval h (by decide) (by omega)).trans h4
  have test : (chosen (r 3) (r 4)).eval c s = word c (rd m 13 (u*c.n+v)) := by
    unfold chosen
    rw [E.eval,eval_index h hu hv e3 e4,ht.same]
  have off : ∀ t, register t 16 = k → ∀ j : Nat, j ≤ 2 →
      (2*r 16+E.lit j).eval c t = 2*k+j := by
    intro t hk j hj
    change word c (word c (word c 2 * (r 16).eval c t) + word c j) = _
    rw [reg_eval h (by decide) (by omega),hk,h.fits (by omega : 2 ≤ _+4*c.n*c.n*c.n),
      h.fits (by omega : 2*k ≤ _+4*c.n*c.n*c.n),h.fits (by omega : j ≤ _+4*c.n*c.n*c.n),
      h.fits (by omega : 2*k+j ≤ _+4*c.n*c.n*c.n)]
  unfold body
  rw [guard_act,test]
  split
  · rfl
  simp only [seq_act,store_act]
  have e1 : (2*r 16+1).eval c s = 2*k+1 := off s ht.count 1 (by decide)
  rw [e1,e3]
  let t := wr c s 24 (2*k+1) u
  have ht4 : register t 4 = v := (read_other (by decide : 24%256 ≠ 0%256)).trans h4
  have ht16 : register t 16 = k := (read_other (by decide : 24%256 ≠ 0%256)).trans ht.count
  have e2 : (2*r 16+2).eval c t = 2*k+2 := off t ht16 2 (by decide)
  have e4' : (r 4).eval c t = v := (reg_eval h (by decide) (by omega)).trans ht4
  change act c (up 16) (wr c t 24 _ _) = _
  rw [e2,e4']
  let w := wr c t 24 (2*k+2) v
  have hw16 : register w 16 = k := (read_other (by decide : 24%256 ≠ 0%256)).trans ht16
  unfold up
  rw [put_act h (by decide)]
  have eu : (r 16+1).eval c w = k+1 := by
    change word c ((r 16).eval c w+word c 1) = _
    rw [reg_eval h (by decide) (by omega),hw16,h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),
      h.fits (by omega : k+1 ≤ _+4*c.n*c.n*c.n)]
  rw [eu]

theorem tape_done (h : Room c) (m : Mem) :
    Tape c m (c.n*c.n) (act c (each 3 fun u => each 4 (body u)) (act c (put 16 0) m)) := by
  apply grid h 3 4 (by decide) (by decide) (by decide) body (Tape c m)
  · rw [put_act h (by decide)]
    refine ⟨fun j => read_other (by decide : 0%256 ≠ 13%256),?_,?_⟩
    · have zero : (0 : E).eval c m = 0 := h.fits (x:=0) (by omega)
      rw [zero]; exact set_get h (by decide) (by omega)
    · intro u _ v _ hi; omega
  · intro k s i x ht hi
    refine ⟨fun j => (read_other (by decide : 0%256 ≠ 13%256)).trans (ht.same j),
      (get_other h (by omega) (by omega : i ≠ 16)).trans ht.count,?_⟩
    intro u hu v hv hl hs
    unfold PairAt setReg
    rw [read_other (by decide : 0%256 ≠ 24%256),read_other (by decide : 0%256 ≠ 24%256)]
    exact ht.pairs u hu v hv hl hs
  intro u hu v hv s ht h3 h4
  rw [emit_word h hu hv s h3 h4 ht]
  let k := tally c m (u*c.n+v)
  have hl : k ≤ c.n*c.n := Nat.le_trans (tally_le _ _ _) (Nat.le_of_lt (packed hu hv))
  have hm : 2*k+2 ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
    rw [Nat.mul_assoc 4 c.n c.n]; omega
  split
  · rename_i hz
    refine ⟨⟨ht.same,?_,?_⟩,h3⟩
    · rw [tally,ite_eq_left hz,Nat.add_zero,ht.count]
    intro a ha b hb hlt hs
    have hn : a*c.n+b ≠ u*c.n+v := fun e => hs (e.symm ▸ hz)
    exact ht.pairs a ha b hb (by omega) hs
  · rename_i hn
    let w := wr c (wr c s 24 (2*k+1) u) 24 (2*k+2) v
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j
      unfold setReg
      rw [read_other (by decide : 0%256 ≠ 13%256),read_other (by decide : 24%256 ≠ 13%256),
        read_other (by decide : 24%256 ≠ 13%256),ht.same]
    · rw [tally,ite_eq_right hn]
      exact set_get h (by decide) (by omega : k+1 ≤ _+4*c.n*c.n*c.n)
    · intro a ha b hb hlt hs
      change PairAt (setReg c w 16 (k+1)) _ _ _
      unfold PairAt setReg w
      rw [read_other (by decide : 0%256 ≠ 24%256),read_other (by decide : 0%256 ≠ 24%256),
        read_write,read_write,read_write,read_write,h.fits hm,
        h.fits (by omega : 2*k+1 ≤ _+4*c.n*c.n*c.n),h.fits (by omega : u ≤ _+4*c.n*c.n*c.n),
        h.fits (by omega : v ≤ _+4*c.n*c.n*c.n)]
      by_cases he : a*c.n+b = u*c.n+v
      · obtain ⟨rfl,rfl⟩ := (distinct hb hv).mp he
        change (if _ then _ else _) = _ ∧ _
        simp [k]
      · have lt : tally c m (a*c.n+b) < k :=
          Nat.lt_of_lt_of_le (tally_lt hs) (tally_mono _ _ (by omega))
        have := ht.pairs a ha b hb (by omega) hs
        unfold PairAt at this
        repeat' first | split | omega
    · change register (setReg c w 16 (k+1)) 3 = _
      rw [get_other h (by decide) (by decide)]
      unfold w register
      rw [read_other (by decide : 24%256 ≠ 0%256),read_other (by decide : 24%256 ≠ 0%256)]
      exact h3

/-- This is an exact representation. Every slot before the count has
one emitting vertex pair and every emitting vertex pair has its ordered slot. -/
structure Encodes (c : Config) (m s : Mem) : Prop where
  same : ∀ j, rd s 13 j = rd m 13 j
  count : rd s 24 0 = tally c m (c.n*c.n)
  forward : ∀ u < c.n, ∀ v < c.n, selected c m (u*c.n+v) →
    tally c m (u*c.n+v) < rd s 24 0 ∧ PairAt s (tally c m (u*c.n+v)) u v
  backward : ∀ j < rd s 24 0, ∃ u < c.n, ∃ v < c.n,
    selected c m (u*c.n+v) ∧ tally c m (u*c.n+v) = j ∧ PairAt s j u v

theorem locate (c : Config) (m : Mem) (k : Nat) (hi : i < tally c m k) :
    ∃ j < k, selected c m j ∧ tally c m j = i := by
  induction k with
  | zero => rw [tally] at hi; omega
  | succ k ih =>
    by_cases smaller : i < tally c m k
    · obtain ⟨j,hj,hg⟩ := ih smaller
      exact ⟨j,by omega,hg⟩
    · rw [tally] at hi
      split at hi
      · omega
      · rename_i h; exact ⟨k,by omega,h,by omega⟩

theorem serialize_correct (h : Room c) (m : Mem) : Encodes c m (act c serialize m) := by
  let s := act c (each 3 fun u => each 4 (body u)) (act c (put 16 0) m)
  have ht : Tape c m (c.n*c.n) s := tape_done h m
  let k := tally c m (c.n*c.n)
  have hk : k ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
    rw [Nat.mul_assoc 4 c.n c.n]; have : k ≤ c.n*c.n := tally_le _ _ _; omega
  unfold serialize
  rw [seq_act,seq_act,store_act]
  change Encodes c m (wr c s 24 ((0:E).eval c s) ((r 16).eval c s))
  have hzero : (0:E).eval c s = 0 := h.fits (x:=0) (by omega)
  have hr : (r 16).eval c s = k := (reg_eval h (by decide) (ht.count.symm ▸ hk)).trans ht.count
  rw [hzero,hr]
  have hc : rd (wr c s 24 0 k) 24 0 = k := by
    rw [read_write,h.fits hk,h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n),ite_eq_left ⟨rfl,rfl⟩]
  have forward (u) (hu : u < c.n) (v) (hv : v < c.n) (hx : selected c m (u*c.n+v)) :
      PairAt (wr c s 24 0 k) (tally c m (u*c.n+v)) u v := by
    unfold PairAt
    rw [read_write,read_write,h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n),
      ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ht.pairs u hu v hv (packed hu hv) hx
  refine ⟨fun j => (read_other (by decide : 24%256 ≠ 13%256)).trans (ht.same j),hc,?_,?_⟩
  · intro u hu v hv hx
    rw [hc]
    exact ⟨Nat.lt_of_lt_of_le (tally_lt hx) (tally_mono _ _ (packed hu hv)),forward u hu v hv hx⟩
  intro j hj
  rw [hc] at hj
  obtain ⟨i,hi,hs,he⟩ := locate _ _ _ hj
  have hp : 0 < c.n := by
    by_cases hz : c.n = 0
    · simp [hz] at hi
    · omega
  have hu : i/c.n < c.n := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have hv := Nat.mod_lt i hp
  have heq : i/c.n*c.n + i%c.n = i := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  refine ⟨_,hu,_,hv,heq.symm ▸ hs,by rw [heq,he],?_⟩
  have := forward _ hu _ hv (by rw [heq]; exact hs)
  rw [heq,he] at this
  exact this

end ShortcutRAM
