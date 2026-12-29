import ExtractLog
namespace ShortcutRAM.Pre
variable {c : Config} {m t : Mem} {i j k d v : Nat}

def maxWrites (c : Config) := slots c*(4*(c.n+1))
def lengthAt (c : Config) (m : Mem) (d : Nat) := word c (rd m 11 d)
def valueAt (c : Config) (m : Mem) (d j : Nat) := word c (rd m 12 (d*c.n+j))
def Listed (c : Config) (m : Mem) (d x : Nat) :=
  ∃ j < lengthAt c m d, valueAt c m d j = x

theorem cap_fit (R : RangeOK c) :
    maxWrites c ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
  have := Nat.mul_le_mul_right (4*(c.n+1)) R.width
  rw [Nat.mul_comm c.n (4*(c.n+1)),Nat.mul_add,Nat.mul_one,Nat.add_mul] at this
  unfold maxWrites; rw [Nat.mul_add,Nat.mul_one];omega

theorem after_len (h : Room c) (R : RangeOK c) (hi : i < slots c)
    (lim : lengthAt c m i + 1 ≤ maxWrites c) (v d : Nat) :
    lengthAt c (appendItem c m i v) d =
      if i=d then lengthAt c m i + 1 else lengthAt c m d := by
  have := R.width
  have := cap_fit R
  unfold appendItem lengthAt
  dsimp only
  rw [read_write,h.fits (by omega : i ≤ _+4*c.n*c.n*c.n),
    read_other (by decide : 12%256 ≠ 11%256),read_other (by decide : 10%256 ≠ 11%256)]
  unfold lengthAt at lim
  simp only [true_and]
  split
  · rw [ww,h.fits (by omega : word c (rd m 11 i)+1 ≤ _+4*c.n*c.n*c.n)]
  · rfl

theorem Log.length (h : Room c) (R : RangeOK c) (p : Log c k m) (hk : k ≤ maxWrites c) :
    ∀ d, lengthAt c m d ≤ k := by
  induction p with
  | empty b =>
    intro d; unfold lengthAt; rw [b 11 (by decide),h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)]
    exact Nat.le_refl _
  | frame _ eq ih =>
    intro d; unfold lengthAt; rw [eq 11 (by decide)];exact ih hk d
  | @push m k i v _ hi ih =>
    intro d
    have b := ih (by omega) i
    have := ih (by omega) d
    rw [after_len h R hi (by omega)]
    split <;> omega
  | slack _ le ih => exact fun d => Nat.le_trans (ih (by omega) d) le

theorem after_list (h : Room c) (R : RangeOK c) (hi : i < slots c)
    (lim : lengthAt c m i + 1 ≤ maxWrites c)
    (ok : ∀ a < slots c, lengthAt c (appendItem c m i v) a ≤ c.n)
    (hd : d < slots c) (x : Nat) :
    Listed c (appendItem c m i v) d x ↔ Listed c m d x ∨ i=d ∧ word c v=x := by
  have li := ok _ hi
  rw [after_len h R hi lim,ite_eq_left rfl] at li
  have hi' := Nat.lt_of_lt_of_le hi R.width
  have hj : lengthAt c m i < c.n := li
  have a := addr_le hi' hj
  have val (j : Nat) (hj' : j < c.n) :
      valueAt c (appendItem c m i v) d j =
        if i=d ∧ lengthAt c m i=j then word c v else valueAt c m d j := by
    change word c (rd (wr c (wr c (wr c m 10 v (i+1)) 12
      (word c (i*c.n)+lengthAt c m i) v) 11 i (lengthAt c m i+1)) 12 (d*c.n+j)) = _
    rw [read_other (by decide : 11%256 ≠ 12%256),read_write,read_other (by decide : 10%256 ≠ 12%256),
      h.fits (by omega : i*c.n ≤ _+4*c.n*c.n*c.n),h.fits a]
    simp only [distinct hj hj',true_and]
    split
    · exact ww _ _
    rfl
  have inc := after_len h R hi lim v d
  have old : lengthAt c m d ≤ lengthAt c (appendItem c m i v) d := by
    rw [inc]; split
    · subst d; omega
    exact Nat.le_refl _
  constructor
  · rintro ⟨j,hj',e⟩
    rw [val _ (Nat.lt_of_lt_of_le hj' (ok _ hd))] at e
    split at e
    · rename_i eq; exact .inr ⟨eq.1,e⟩
    · rename_i eq
      refine .inl ⟨j,?_,e⟩
      rw [inc] at hj'
      by_cases z : i=d
      · subst d; rw [ite_eq_left rfl] at hj'; omega
      rw [ite_eq_right z] at hj'; exact hj'
  · rintro (⟨j,hj',e⟩|⟨rfl,e⟩)
    · have lt := Nat.lt_of_lt_of_le hj' old
      refine ⟨j,lt,?_⟩
      rw [val _ (Nat.lt_of_lt_of_le lt (ok _ hd)),ite_eq_right _]
      · exact e
      rintro ⟨rfl,eq⟩; omega
    · refine ⟨lengthAt c m i,?_,?_⟩
      · rw [inc,ite_eq_left rfl];omega
      rw [val _ hj,ite_eq_left ⟨rfl,rfl⟩,e]
end ShortcutRAM.Pre
