import Pick
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre
variable {c : Config} {m t u : Mem} {d a : ℕ} {l : List (Fin c.n)}

def Stored (c : Config) (m : Mem) (d : ℕ) (l : List (Fin c.n)) :=
  lengthAt c m d = l.length ∧ ∀ j, ∀ hj : j < l.length, valueAt c m d j = l[j].val

theorem Stored.frame (w : Stored c m d l) (s : sameLists m t) : Stored c t d l := by
  simpa only [Stored,lengthAt,valueAt,s 11 (by decide),s 12 (by decide)] using w

def Keeps (c : Config) (m t : Mem) (d : ℕ) := ∀ a < c.n, a ≠ d → ∀ l : List (Fin c.n),
  l.length ≤ c.n → Stored c m a l → Stored c t a l

theorem Keeps.frame (k : Keeps c m t d) (s : sameLists t u) : Keeps c m u d :=
  fun a ha ne l hl e => (k a ha ne l hl e).frame s

theorem length_written (hd : d < c.n) (w : Stored c m d l) (lt : l.length < c.n) (v : Fin c.n)
    (a : ℕ) : lengthAt c (appendItem c m d v.val) a =
    if d=a then l.length+1 else lengthAt c m a := by
  have h := space c
  have e := w.1
  unfold lengthAt at e ⊢
  simp only [appendItem,read_write,show ¬12%256=11%256 by decide,
    show ¬10%256=11%256 by decide,false_and,ite_false,true_and,h.fits (x:=d) (by omega),e]
  split
  · rw [ww,h.fits (x:=l.length+1) (by omega)]
  · rfl

theorem value_written (hd : d < c.n) (w : Stored c m d l) (lt : l.length < c.n) (v : Fin c.n)
    (a : ℕ) {j : ℕ} (hj : j < c.n) : valueAt c (appendItem c m d v.val) a j =
    if d=a ∧ l.length=j then v.val else valueAt c m a j := by
  have h := space c
  have e := w.1
  have le := addr_le hd lt
  unfold lengthAt at e
  unfold valueAt
  simp only [appendItem,read_write,show ¬11%256=12%256 by decide,show ¬10%256=12%256 by decide,
    false_and,ite_false,true_and,h.fits (x:=d*c.n) (by omega),e,h.fits le,distinct lt hj]
  split
  · rw [ww,h.fits (x:=v.val) (by omega)]
  · rfl

theorem Stored.snoc (w : Stored c m d l) (hd : d < c.n) (lt : l.length < c.n) (v : Fin c.n) :
    Stored c (appendItem c m d v.val) d (l ++ [v]) := by
  constructor
  · rw [length_written hd w lt,ite_eq_left rfl];simp
  intro j hj
  have hi : j < l.length+1 := by simpa using hj
  rw [value_written hd w lt v d (by omega : j < c.n)]
  by_cases he : l.length = j
  · subst j; simp
  rw [ite_eq_right (fun h => he h.2),List.getElem_append_left (by omega)]
  exact w.2 _ _

theorem Keeps.snoc (k : Keeps c m t d) (w : Stored c t d l) (hd : d < c.n)
    (lt : l.length < c.n) (v : Fin c.n) : Keeps c m (appendItem c t d v.val) d := by
  intro a ha ne xs len h
  have old := k a ha ne xs len h
  refine ⟨?_,fun j hj => ?_⟩
  · rw [length_written hd w lt,ite_eq_right (Ne.symm ne)];exact old.1
  rw [value_written hd w lt v a (hj.trans_le len),ite_eq_right (fun h => ne h.1.symm)]
  exact old.2 j hj
end ShortcutRAM.Dense
