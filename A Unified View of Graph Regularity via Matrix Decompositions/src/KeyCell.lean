import KeyOrder
namespace GraphRegularity.Gate.Blocks
open Addr Machine
variable {n w : ℕ} {a : Bank} {e : Env} {d : Data n} (P : Occ.Part (Fin n))
  (x : Fin P.k × Fin P.k)
def localM (M : MatrixQ n) := (RefineRun.localQuery (Equiv.refl _) M P.f x).1
theorem entry (M : MatrixQ n) (i j : Fin n) :
    localM P x M (i,j) =
      if decide (P.f i = x.1) && decide (P.f j = x.2) then M (i,j) else 0 := by
  rw [localM,RefineRun.localQuery,RefineRun.tab_eq]
  rfl
theorem small {b : ℕ} (h : WL.Sized b d.M) : WL.Sized b (localM P x d.M) := by
  rintro ⟨i,j⟩
  rw [entry]
  split
  · exact h _
  · rw [Rat.cast_zero]; exact Cost.Bits.zero

theorem cell (h : Ready n a) (hm : e.mem = memory w d) (s : Rows)
    (hg : e.grid = reply (pair P x) ++ s)
    (i j : Fin n) (f : Ref a .i i) (g : Ref a .j j) :
    Builds a e w inclusion (testTime n (testTime n (cap n w)))
      (.lit (localM P x d.M (i,j))) := by
  have z := zeroT h (d := d) hm
  have m := matrixT h (d := d) hm f g
  have u := plus a .i f.ok
  have v := (plus a .size (by decide)).seq ((bump a).seq (plus a .j g.ok))
  rw [f.val] at u
  rw [h.hn,g.val,← add_assoc n 1 j.val] at v
  rw [reply_eq,List.append_assoc] at hg
  have len (t : Fin P.k) : (row (group P t)).length = n+1 := by simp [row,group]
  have left : At e.grid i.val (some (decide (P.f i = x.1))) := by
    rw [hg,At,List.getElem?_append_left (by rw [len]; omega)]
    simp [row,group]
  have right : At e.grid (n+1+j.val) (some (decide (P.f j = x.2))) := by
    rw [hg,At,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [len]; omega)]
    simp [row,group]
  have t := bitT h v right (by omega) (by unfold addCost; omega) m z
  have q := bitT h u left (by omega) (by unfold addCost; omega) t
    (z.mono (by unfold testTime; omega))
  rw [entry]
  by_cases e₁ : P.f i = x.1 <;> by_cases e₂ : P.f j = x.2 <;>
    simpa [inclusion,e₁,e₂] using q
end GraphRegularity.Gate.Blocks
