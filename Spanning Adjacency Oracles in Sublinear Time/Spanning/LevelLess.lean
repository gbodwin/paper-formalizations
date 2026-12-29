import Spanning.LevelLimb

namespace Spanning.Levels.Limb
variable {b x y : ℕ}

def Rel (p : Bool) (x y : ℕ) := x < y ∨ x = y ∧ p = true

def step (p : Bool) (x y : ℕ) :=
  if x = y then p else decide (x < y)

theorem smaller (hx : x < b) {a c : ℕ} (h : a < c) :
    x+b*a < y+b*c := by
  have e := Nat.mul_le_mul_left b h
  rw [Nat.mul_succ] at e
  omega

theorem compare_step (p : Bool) (hx : x < b) (hy : y < b) (a c : ℕ) :
    Rel (step p x y) a c ↔ Rel p (x+b*a) (y+b*c) := by
  rcases lt_trichotomy a c with h|h|h
  · exact iff_of_true (Or.inl h) (Or.inl (smaller hx h))
  · subst c
    by_cases e : x = y <;> simp [e,Rel,step]
  · have e : y+b*c < x+b*a := smaller hy h
    unfold Rel
    omega

def scan : Bool → List ℕ → List ℕ → Memory.CPU.Task Bool
| p,[],_ => ⟨p,1⟩
| p,_::_,[] => ⟨p,1⟩
| p,x::xs,y::ys =>
  let q := scan (step p x y) xs ys
  ⟨q.val,q.steps+10⟩

theorem scan_ok (p : Bool) {xs ys : List ℕ} (a : Valid b xs) (c : Valid b ys)
    (l : xs.length = ys.length) :
    ((scan p xs ys).val = true ↔ Rel p (value b xs) (value b ys)) ∧
    (scan p xs ys).steps = 1+10*xs.length := by
  induction xs generalizing p ys with
  | nil =>
    have e : ys = [] := List.length_eq_zero_iff.mp l.symm
    simp [e,scan,value,Rel]
  | cons x xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      obtain ⟨u,v⟩ := ih (step p x y) (fun i hi => a i (List.mem_cons_of_mem _ hi))
        (fun i hi => c i (List.mem_cons_of_mem _ hi)) (Nat.succ.inj l)
      simp only [scan,value,List.length_cons]
      exact ⟨u.trans (compare_step p (a x List.mem_cons_self) (c y List.mem_cons_self) _ _),
        by omega⟩

end Spanning.Levels.Limb
