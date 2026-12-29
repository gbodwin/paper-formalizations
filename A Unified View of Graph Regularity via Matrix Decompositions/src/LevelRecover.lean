import LevelStep
namespace GraphRegularity.Gate.Level
def out (l r : List ℚ) :=
  (r.dedup.filter fun x => decide (0 < x)).flatMap fun x => row (Mask.bits l x)
theorem cons (l r : List ℚ) (x : ℚ) :
    out l (x::r) = if decide (x ∈ r ∨ x ≤ 0) then out l r
      else row (Mask.bits l x) ++ out l r := by
  by_cases h : x ∈ r
  · simp [out,List.dedup_cons_of_mem h,h]
  · rw [out,List.dedup_cons_of_notMem h]
    by_cases t : 0 < x
    · simp [t,h,not_le.mpr t,out]
    · simp [t,h,le_of_not_gt t,out]
variable {w : ℕ} {l s : List ℚ}
theorem collect (h : Sized w (0::(l ++ s))) (a r : List ℚ) (e : l = a ++ r) :
    let m := table w (0::(l ++ s))
    Within step (a.length*per w (0::(l ++ s)).length l.length+1)
      (.next m a.length l.length (out l r)) (.done m l.length (out l l)) := by
  intro m
  induction a using List.reverseRecOn generalizing r with
  | nil =>
    rw [List.length_nil,zero_mul]
    rw [List.nil_append] at e
    subst r
    exact .one rfl
  | append_singleton a t ih =>
    have eq : l = a ++ t::r := by simpa using e
    have u : Addr.At (0::(l ++ s)) (a.length+1) t := by
      rw [eq,Addr.At,List.getElem?_cons_succ,List.append_assoc,List.getElem?_append_right le_rfl,
        Nat.sub_self]; rfl
    have v : l.drop (a.length+1) = r := by
      rw [e]; exact List.drop_left' (by simp)
    have z := one h u (out l r)
    dsimp only at z
    rw [v,← cons] at z
    rw [List.length_append,List.length_singleton,Nat.succ_mul,Nat.add_comm (a.length * _),Nat.add_assoc]
    exact z.trans (ih _ eq)

theorem copyT (m : Store) (n i j : ℕ) :
    Trace step (n+1) (.copy m n i j) (.next m (i+n) (j+n) []) := by
  induction n generalizing i j with
  | zero => exact .cons rfl (.refl _)
  | succ n ih =>
    rw [show i+(n+1) = i+1+n by omega,show j+(n+1) = j+1+n by omega]
    exact .cons rfl (ih _ _)
def cost (w N n : ℕ) := n+1+(n*per w N n+1)
theorem recover (h : Sized w (0::(l ++ s))) :
    let m := table w (0::(l ++ s))
    let n := l.length
    Within step (cost w (0::(l ++ s)).length n)
      (.copy m n 0 0) (.done m n (out l l)) := by
  intro m n
  have u := copyT m n 0 0
  rw [zero_add] at u
  exact (Within.exactT u).trans (collect h l [] (List.append_nil _).symm)
end GraphRegularity.Gate.Level
