import Colors
namespace ShortcutRAM.Pre
variable {c : Config} {m : Mem} {k : Nat}

def Matches (c : Config) (m : Mem) (x : Nat) :=
  (rd m 10 x = 0 ∧ ∀ d < slots c, ¬Listed c m d x) ∨
  ∃ d < slots c, rd m 10 x = d+1 ∧ Listed c m d x

theorem Log.matchesColor (h : Room c) (R : RangeOK c) (p : Log c k m)
    (hk : k ≤ maxWrites c) (ok : ∀ a < slots c, lengthAt c m a ≤ c.n) (x : Nat) :
    Matches c m x := by
  induction p with
  | empty b =>
    left
    refine ⟨b 10 (by decide) _,?_⟩
    intro d _ hh
    obtain ⟨j,hj,_⟩ := hh
    unfold lengthAt at hj
    rw [b 11 (by decide),h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)] at hj
    omega
  | frame _ eq ih =>
    have old := ih hk (by
      intro d hd; have e := ok _ hd
      unfold lengthAt at e; rw [eq 11 (by decide)] at e; exact e)
    simpa only [Matches,Listed,lengthAt,valueAt,eq 10 (by decide),eq 11 (by decide),eq 12 (by decide)]
      using old
  | slack _ le ih => exact ih (by omega) ok
  | @push m k i v prev hi ih =>
    have limit : lengthAt c m i + 1 ≤ maxWrites c := by
      have := prev.length h R (by omega) i
      omega
    have old := ih (by omega) (by
      intro d hd
      have e := ok _ hd
      rw [after_len h R hi limit] at e
      split at e
      · subst d; omega
      exact e)
    have color : rd (appendItem c m i v) 10 x =
        if word c v = x then i+1 else rd m 10 x := by
      have := R.width
      unfold appendItem
      dsimp only
      rw [read_other (by decide : 11%256 ≠ 10%256),read_other (by decide : 12%256 ≠ 10%256),
        read_write,h.fits (by omega : i+1 ≤ _+4*c.n*c.n*c.n)]
      simp
    unfold Matches
    rw [color]
    split
    · rename_i e
      exact .inr ⟨i,hi,rfl,(after_list h R hi limit ok hi x).mpr (.inr ⟨rfl,e⟩)⟩
    · rename_i ne
      rcases old with ⟨z,no⟩|⟨d,hd,col,ex⟩
      · exact .inl ⟨z,fun d hd q =>
          ((after_list h R hi limit ok hd x).mp q).elim (no _ hd) (fun e => ne e.2)⟩
      exact .inr ⟨d,hd,col,(after_list h R hi limit ok hd x).mpr (.inl ex)⟩

theorem color_witness (h : Room c) (R : RangeOK c) (x : Nat) :
    (word c (rd (start c) 10 x) = 0 ∧ ∀ d < slots c, ∀ j < size c d, item c d j ≠ x) ∨
    ∃ d < slots c, word c (rd (start c) 10 x) = d+1 ∧ ∃ j < size c d, item c d j = x := by
  have hw := R.width
  have p := (log_all h R).matchesColor h R (Nat.le_refl _) R.lens x
  rcases p with ⟨z,no⟩|⟨d,hd,col,ex⟩
  · left
    rw [z,h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)]
    exact ⟨rfl,fun d hd j hj eq => no d hd ⟨j,hj,eq⟩⟩
  right
  rw [col,h.fits (by omega : d+1 ≤ _+4*c.n*c.n*c.n)]
  exact ⟨d,hd,rfl,ex⟩
end ShortcutRAM.Pre
