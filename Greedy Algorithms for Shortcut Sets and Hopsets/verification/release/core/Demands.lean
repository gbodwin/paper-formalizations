import DemandScan
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m : Mem} {s d : Nat}

theorem important_reg (c : Config) (m : Mem) (i j a b : Nat) :
    Important c (setReg c m i j) a b ↔ Important c m a b := by
  unfold Important setReg; rw [read_other (by decide : 0%256 ≠ 19%256)]

theorem one_chain (h : Room c) (R : RangeOK c) (hs : s < c.n) (hd : d < slots c)
    (st : Static c m) (e3 : register m 3 = s) (e4 : register m 4 = d) :
    let w := act c (oneChain (r 3) (r 4)) m
    Progress c s d (size c d) w ∧ ∀ a < c.n, ∀ b < c.n,
      Important c w a b ↔ Important c m a b ∨ a = s ∧ contributes c s d (size c d) b := by
  dsimp only
  have one : (1:E).eval c m = 1 := h.fits (x:=1) (by omega)
  rw [oneChain,seq_act,put_act h (by decide),one]
  let t := setReg c m 5 1
  have sx : register t 3 = s := (get_other h (by decide) (by decide)).trans e3
  have sy : register t 4 = d := (get_other h (by decide) (by decide)).trans e4
  have p : Static c t := st.reg h (by decide) (by decide) _
  have e : (len (r 4)).eval c t = size c d := by
    rw [len,E.eval,small h (Nat.lt_of_lt_of_le hd R.width) (by decide) sy,p.2 _ (by decide)]; rfl
  apply bounded_loop c 6 _ e (R.lens d hd) _ (fun j w =>
    Progress c s d j w ∧ ∀ a < c.n, ∀ b < c.n,
      Important c w a b ↔ Important c m a b ∨ a = s ∧ contributes c s d j b)
  · have o : register t 5 = 1 := set_get h (by decide) (by omega)
    refine ⟨⟨p,sx,sy,Nat.le_of_eq o,?_⟩,?_⟩
    · rw [o];simp [priorFree]
    · intro a _ b _; simp [t,important_reg,contributes]
  intro j hj u hu
  have hj' := Nat.lt_of_lt_of_le hj (R.lens _ hd)
  have v := visit_eq h R hs hd hj (hu.1.reg h) (set_small h hj' _ (by decide))
  refine ⟨v.1,?_⟩
  intro a ha b hb
  rw [v.2 a ha b hb,important_reg,hu.2 a ha b hb,more]
  grind

def anyChain (c : Config) (s k b : Nat) := ∃ d < k, contributes c s d (size c d) b

theorem anyMore (c : Config) (s k b : Nat) :
    anyChain c s (k+1) b ↔ anyChain c s k b ∨ contributes c s k (size c k) b := by
  constructor
  · rintro ⟨d,hd,hh⟩
    by_cases e : d = k
    · subst d; exact .inr hh
    exact .inl ⟨d,by omega,hh⟩
  · rintro (⟨d,hd,hh⟩|hh)
    · exact ⟨d,by omega,hh⟩
    exact ⟨k,by omega,hh⟩

theorem one_source (h : Room c) (R : RangeOK c) (hs : s < c.n)
    (st : Static c m) (e3 : register m 3 = s) :
    let w := act c (oneSource (r 3)) m
    Static c w ∧ register w 3 = s ∧ ∀ a < c.n, ∀ b < c.n,
      Important c w a b ↔ Important c m a b ∨ a = s ∧ anyChain c s (slots c) b := by
  have ew : width.eval c m = slots c :=
    (reg_eval h (by decide) (by rw [st.1]; have := R.width;omega)).trans st.1
  dsimp only [oneSource]
  apply bounded_loop c 4 _ ew R.width _ (fun k w =>
    Static c w ∧ register w 3 = s ∧ ∀ a < c.n, ∀ b < c.n,
      Important c w a b ↔ Important c m a b ∨ a = s ∧ anyChain c s k b)
  · exact ⟨st,e3,by simp [anyChain]⟩
  intro d hd u hu
  have v := one_chain h R hs hd (hu.1.reg h (by decide) (by decide) d)
    ((get_other h (by decide) (by decide)).trans hu.2.1)
    (set_small h (Nat.lt_of_lt_of_le hd R.width) _ (by decide))
  refine ⟨v.1.fixed,v.1.src,?_⟩
  intro a ha b hb
  rw [v.2 a ha b hb,important_reg,hu.2.2 a ha b hb,anyMore]
  grind

def lists (c : Config) := act c (prepare >>ₛ cover >>ₛ fourHop) (raw c)
def finish := put 8 1 >>ₛ put 15 0

theorem start_lists (c : Config) : start c = act c finish (act c entries (lists c)) := by
  simp only [start,finish,lists,raw,seq_act]

theorem scan_demands (h : Room c) (R : RangeOK c) (a : Nat) (ha : a < c.n)
    (b : Nat) (hb : b < c.n) : Important c (start c) a b ↔ anyChain c a (slots c) b := by
  have st : Static c (lists c) := by
    unfold Static slots
    rw [start_lists]
    refine ⟨?_,?_⟩
    · rw [reg_fixed h _ _ (by decide),reg_fixed h _ _ (by decide)]
    intro d hd j
    rw [frame _ _ _ (by rcases hd with rfl|rfl|rfl <;> decide),
      frame _ _ _ (by rcases hd with rfl|rfl|rfl <;> decide)]
  have empty (z : Nat) : rd (lists c) 19 z = 0 := by
    unfold lists
    rw [frame _ _ _ (by decide +kernel)]
    suffices ∀ k, rd (load c k).1 19 z = 0 from this _
    intro k
    induction k with
    | zero => simp [load,rd]
    | succ k ih =>
      simp only [load]; split
      · exact ih
      exact (read_other (by decide : 1%256 ≠ 19%256)).trans ih
  have full : Static c (act c entries (lists c)) ∧
      ∀ i < c.n, ∀ j < c.n, Important c (act c entries (lists c)) i j ↔
        i < c.n ∧ anyChain c i (slots c) j := by
    apply each_inv h 3 oneSource (fun k w => Static c w ∧
      ∀ i < c.n, ∀ j < c.n, Important c w i j ↔ i < k ∧ anyChain c i (slots c) j)
    · exact ⟨st,by simp [Important,empty,h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)]⟩
    intro s hs u hu
    have p := one_source h R hs (hu.1.reg h (by decide) (by decide) s) (set_small h hs _ (by decide))
    refine ⟨p.1,?_⟩
    intro i hi j hj
    rw [p.2.2 i hi j hj,important_reg,hu.2 i hi j hj]
    grind
  unfold Important
  rw [start_lists,frame _ _ _ (by decide)]
  exact (full.2 a ha b hb).trans (and_iff_right ha)
end ShortcutRAM.Pre
