import OrbitPlay
namespace GraphRegularity.Gate.LearnRun
open Machine Addr Orbit Cost
variable {n w j b : ℕ} {P : ℚ} {e : Env} {r : Bank} {xs : List (DistQ n)}
def data (n j : ℕ) (P : ℚ) (xs : List (DistQ n)) := fields n j P ++ xs.flatMap Addr.row
def header (w n j : ℕ) (P : ℚ) := table w (fields n j P)
def mem (w j : ℕ) (P : ℚ) (xs : List (DistQ n)) := table w (data n j P xs)
def ptr : ℕ → Cmd
  | 0 => Launch.ptr 5
  | k+1 => ptr k ⋉ .add .size .ptr
def pointer (n k : ℕ) := Launch.seek 5 + k*(addCost n+1)
theorem ptrT (h : Ready n r) (k : ℕ) :
    Offset r (ptr k) (pointer n k) (5+k*n) := by
  induction k with
  | zero => simp only [pointer,zero_mul,add_zero]; exact Launch.ptrT h 5
  | succ k ih =>
    have a := plus r .size (by decide)
    rw [h.hn] at a
    rw [show pointer n (k+1)=pointer n k+addCost n+1 by unfold pointer;ring,
      show 5+(k+1)*n=5+k*n+n by ring]
    exact ih.seq a
def entry (k : ℕ) (z : Reg) := (ptr k ⋉ .add z .ptr) ⋉ .load
def indexTime (n w k : ℕ) := pointer n k+addCost n+1+readTime w (5+k*n+n)+1
theorem entryT {z : Reg} {i : Fin n} {k : ℕ} {x : DistQ n}
    (h : Ready n r) (hm : e.mem = mem w j P xs) (hi : Ref r z i) (hx : At xs k x) :
    Builds r e w (entry k z) (indexTime n w k) (.lit (x i)) := by
  have a := (ptrT h k).seq (plus r z hi.ok)
  rw [hi.val] at a
  have t : At (data n j P xs) (5+k*n+i.val) (x i) := by
    rw [add_assoc 5]
    unfold data At
    rw [List.getElem?_append_right (by simp [fields]),show (fields n j P).length=5 from rfl,
      Nat.add_sub_cancel_left]
    exact At.flat Addr.row hx (by simp [Addr.row]) (atRange x i)
  obtain ⟨v,u⟩ := List.getElem?_eq_some_iff.mp t
  rw [← u]
  apply (literal h.hp (xs:=data n j P xs) hm a v).mono
  unfold indexTime addCost readTime readCost
  gcongr <;> omega

theorem mem_eq (w j : ℕ) (P : ℚ) (xs : List (DistQ n)) :
    mem w j P xs = header w n j P ++ xs.flatMap (vcode w) := by
  simp [mem,table,data,header,List.flatMap_assoc];rfl
theorem input_eq (w j : ℕ) (P : ℚ) (x : DistQ n) :
    Orbit.input w j P x = header w n j P ++ vcode w x := by simp [Orbit.input,header,vcode,table]
theorem lenH (w n j : ℕ) (P : ℚ) : (header w n j P).length = 5*(w+1) :=
  table_length _ _
theorem lenX (w : ℕ) (x : DistQ n) : (vcode w x).length = n*(w+1) := by
  simp [vcode,Addr.row]
end GraphRegularity.Gate.LearnRun
