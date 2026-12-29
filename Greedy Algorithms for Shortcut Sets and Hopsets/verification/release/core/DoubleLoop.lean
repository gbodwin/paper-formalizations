import MedQueue
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}
open PathBlocks PathFour
variable {b : ℕ}

def ba := atWord 14 (r 4)
def bk := atWord 15 (r 4)
def Header (c : Config) (m : Mem) (a k : ℕ) := ba.eval c m = a ∧ bk.eval c m = k

theorem header_of (t : Tape BQ m i ((a,k)::xs)) (reg : register m 4=i)
    (hi : i ≤ 2*c.n) (low : a+k ≤ c.n) : Header c m a k := by
  have h := space c
  have idx := readR (c:=c) (by decide) reg (by unfold Fits;omega)
  constructor
  · rw [ba,E.eval,idx,show rd m 14 i=a from t.first.1];exact h.fits (by omega)
  rw [bk,E.eval,idx,show rd m 15 i=k from t.first.2];exact h.fits (by omega)

theorem Header.move (p : Header c m a k) (r4 : register t 4 = register m 4)
    (l : ∀ j, rd t 14 j = rd m 14 j) (r' : ∀ j, rd t 15 j = rd m 15 j) : Header c t a k := by
  have e : (r 4).eval c t = (r 4).eval c m := by
    change word c (register t 4) = word c (register m 4)
    rw [r4]
  unfold Header ba bk at *
  simp only [E.eval,e,l,r'] at *;exact p

theorem Header.fixed (p : Header c m a k) (z : Cmd)
    (h : clear 4 z = true) (h14 : avoids 14 z = true) (h15 : avoids 15 z = true) :
    Header c (act c z m) a k :=
  p.move (reg_fixed (space c) _ _ h) (frame _ _ _ h14) (frame _ _ _ h15)

theorem Header.reg (p : Header c m a k) {r : ℕ} (hr : r ≤ 64) (ne : r≠4)
    (v : ℕ) : Header c (setReg c m r v) a k :=
  p.move (get_other (space c) hr ne) (fun _ => read_other (by decide)) (fun _ => read_other (by decide))

def doubleStep := guard (r 9 <ₛ bk) (put 9 (2*r 9) >>ₛ up 10)
def logarithm := put 9 1 >>ₛ put 10 0 >>ₛ each 11 (fun _ => doubleStep)
def setCount := put 12 ((bk+r 10-1)/r 10)

theorem double_exact (p : Header c m a k) (hk : 2 < k) (low : k ≤ c.n) :
    register (act c logarithm m) 10 = Nat.clog 2 k := by
  have h := space c
  let b := Nat.clog 2 k
  have lb : b < k := clog_lt_input hk
  let I := fun j t => Header c t a k ∧ ∃ y, y ≤ b ∧ (j=y ∨ y=b) ∧
    register t 10=y ∧ register t 9=2^y ∧ 2^y ≤ 2*k
  suffices I c.n (act c logarithm m) by
    obtain ⟨_,y,_,_,e,_⟩ := this
    change _ = b;omega
  rw [logarithm,seq_act,seq_act]
  apply each_inv h 11 (fun _ => doubleStep) I
  · refine ⟨(p.fixed _ (by decide) (by decide) (by decide)).fixed _ (by decide) (by decide) (by decide),
      0,Nat.zero_le _,Or.inl rfl,?_,?_,by simp;omega⟩
    · rw [put_act h (by decide)];exact set_get h (by decide) (x:=0) (by omega)
    rw [reg_fixed h (put 10 0) _ (by decide),put_act h (by decide),pow_zero]
    exact set_get h (by decide) (x:=1) (by omega)
  rintro j hj t ⟨hd,y,le,eq,e10,e9,bnd⟩
  let z := setReg c t 11 j
  have head : Header c z a k := hd.reg (by decide) (by decide) _
  have z9 : register z 9=2^y := (get_other h (by decide) (by decide)).trans e9
  have z10 : register z 10=y := (get_other h (by decide) (by decide)).trans e10
  have r9 := readR (c:=c) (by decide) z9 (by unfold Fits;omega)
  have iff : b ≤ y ↔ k ≤ 2^y := Nat.clog_le_iff_le_pow (by decide)
  refine ⟨head.fixed _ (by decide) (by decide) (by decide),?_⟩
  rw [doubleStep,guard_act,test_lt,r9,head.2]
  by_cases lt : 2^y < k
  · rw [ite_eq_left lt,ite_eq_right Nat.one_ne_zero,seq_act]
    have yb : y < b := lt_of_not_ge (fun e => lt.not_ge (iff.mp e))
    let w := act c (put 9 (2*r 9)) z
    have w10 : register w 10=y := (reg_fixed h _ _ (by decide)).trans z10
    refine ⟨y+1,by omega,by omega,?_,?_,by rw [pow_succ];omega⟩
    · rw [up,put_act h (by decide),evaladd,readR (by decide) w10 (by unfold Fits;omega),
        show (1:E).eval c w=1 from rfl,h.fits (x:=y+1) (by omega)]
      exact set_get h (by decide) (by omega)
    rw [reg_fixed h (up 10) _ (by decide),put_act h (by decide),evalmul,r9,
      show (2:E).eval c z=2 from rfl,h.fits (x:=2*2^y) (by omega),pow_succ,mul_comm]
    exact set_get h (by decide) (by omega)
  rw [ite_eq_right lt,ite_eq_left rfl]
  exact ⟨y,le,.inr (le.antisymm (iff.mpr (by omega))),z10,z9,bnd⟩

theorem count_exact (p : Header c m a k) (hk : 2 < k) (low : k ≤ c.n) :
    register (act c setCount (act c logarithm m)) 12 = count k (Nat.clog 2 k) := by
  have h := space c
  have hb := clog_lt_input hk
  have hd := p.fixed logarithm (by decide) (by decide) (by decide)
  have e := readR (c:=c) (by decide) (double_exact p hk low) (by unfold Fits;omega)
  have v : ((bk+r 10-1)/r 10).eval c (act c logarithm m) = count k (Nat.clog 2 k) := by
    change word c ((bk+r 10-1).eval c _ / (r 10).eval c _) = _
    rw [evalsub,evaladd,hd.2,e,h.fits (x:=k+Nat.clog 2 k) (by omega),
      show (1:E).eval c (act c logarithm m)=1 from rfl,h.fits (x:=k+Nat.clog 2 k-1) (by omega),
      PathBlocks.count,Nat.ceilDiv_eq_add_pred_div]
    exact h.fits ((Nat.div_le_self _ _).trans (by omega))
  have lim := PathOutput.count_le_size k (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k))
  rw [setCount,put_act h (by decide),v]
  exact set_get h (by decide) (by omega)
end ShortcutRAM.Dense
