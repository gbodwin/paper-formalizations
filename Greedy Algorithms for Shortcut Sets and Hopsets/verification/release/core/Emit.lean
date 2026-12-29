import LastPass

namespace ShortcutRAM.Dense
open Pre Cache E Cmd
variable {c : Config} {d i j : ℕ} {m : Mem}
def selectedAt (c : Config) (m : Mem) (u v : Fin c.n) := rd m 13 (u.val*c.n+v.val) ≠ 0

def staticRow (c : Config) (m : Mem) (d : ℕ) := Static c m ∧ register m 3 = d

theorem readItem (R : RangeOK c) (hd : d < slots c) (s : staticRow c m d)
    {a : E} (hi : i < size c d) (ei : a.eval c m = i) :
    (vertex (r 3) a).eval c m = item c d i := by
  have h := space c
  have dd := hd.trans_le R.width
  rw [vertex,E.eval,eval_index h dd (hi.trans_le (R.lens d hd)) (small h dd (by decide) s.2)
    ei,s.1.2 12 (by decide)]
  rfl

theorem emit_pair (R : RangeOK c) (hd : d < slots c) (s : staticRow c m d)
    {a b : E} (hi : i < size c d) (hj : j < size c d) (ei : a.eval c m = i)
    (ej : b.eval c m = j) (u v : Fin c.n) :
    selectedAt c (act c (emit (r 3) a b) m) u v ↔ selectedAt c m u v ∨
      i < j ∧ item c d i = u.val ∧ item c d j = v.val := by
  have h := space c
  have g : (a <ₛ b).eval c m = if i < j then 1 else 0 := by
    change word c (if a.eval c m < b.eval c m then 1 else 0) = _
    rw [ei,ej]
    split <;> exact h.fits (by omega)
  rw [emit,guard_act,g]
  by_cases e : i < j
  · have x := R.labels _ hd _ hi
    have y := R.labels _ hd _ hj
    rw [ite_eq_left e,ite_eq_right (by decide : ¬(1:ℕ)=0),store_act,eval_index h x y
        (readItem R hd s hi ei) (readItem R hd s hj ej)]
    have one : (1:E).eval c m = 1 := h.fits (x:=1) (by omega)
    simp only [selectedAt,read_write,h.fits (addr_le x y),one,h.fits (x:=1) (by omega),
      distinct y v.isLt,true_and,e]
    split
    · rename_i a; simp [a]
    · rename_i a; rw [or_iff_left a]
  simp [e]

def consecutive (x : E) := doFor 4 1 (len x-1) fun i => emit x i (i+1)
def adjPrefix (c : Config) (d k : ℕ) (u v : Fin c.n) :=
  ∃ i < k, item c d i = u.val ∧ item c d (i+1) = v.val

theorem neighbors (R : RangeOK c) (hd : d < slots c) (s : staticRow c m d) :
    ∀ u v : Fin c.n, selectedAt c (act c (consecutive (r 3)) m) u v ↔
      selectedAt c m u v ∨ adjPrefix c d (size c d-1) u v := by
  have h := space c
  have dd := hd.trans_le R.width
  have lens := R.lens d hd
  have lenOK : (len (r 3)).eval c m = size c d := by
    rw [len,E.eval,small h dd (by decide) s.2,s.1.2 11 (by decide)];rfl
  have e : (len (r 3)-1).eval c m = size c d-1 := by
    rw [evalsub,lenOK,show (1:E).eval c m=1 from h.fits (x:=1) (by omega)]
    exact h.fits (by omega)
  let I (i : ℕ) (t : Mem) := staticRow c t d ∧ ∀ u v : Fin c.n,
    selectedAt c t u v ↔ selectedAt c m u v ∨ adjPrefix c d i u v
  suffices I (size c d-1) (act c (consecutive (r 3)) m) from this.2
  apply bounded_loop c 4 _ e (by omega) (fun i => emit (r 3) i (i+1)) I
  · exact ⟨s,by simp [adjPrefix]⟩
  intro i hi t p
  let z := setReg c t 4 i
  have st : staticRow c z d := ⟨p.1.1.reg h (by decide) (by decide) i,
    (get_other h (by decide) (by decide)).trans p.1.2⟩
  refine ⟨⟨st.1.act h _ (by decide) (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide),
    (reg_fixed h _ _ (by decide)).trans st.2⟩,?_⟩
  intro u v
  have ei := small h (show i < c.n by omega) (d:=4) (by decide)
    (set_small h (by omega : i < c.n) t (by decide))
  have ej : (r 4+1).eval c z = i+1 := by
    rw [evaladd,ei,show (1:E).eval c z=1 from h.fits (x:=1) (by omega)]
    exact h.fits (by omega)
  have old : selectedAt c z u v ↔ selectedAt c t u v := by
    unfold selectedAt z setReg; rw [read_other (by decide : 0%256 ≠ 13%256)]
  rw [emit_pair R hd st (by omega : i < size c d) (by omega : i+1 < size c d) ei ej,old,p.2]
  simp only [Nat.lt_add_one_iff,Nat.le_refl,true_and,or_assoc]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨j,hj,mem⟩|mem)
    · exact ⟨j,by omega,mem⟩
    exact ⟨i,by omega,mem⟩
  · rintro ⟨j,hj,mem⟩
    rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with a|rfl
    · exact Or.inl ⟨j,a,mem⟩
    exact Or.inr mem
end ShortcutRAM.Dense
