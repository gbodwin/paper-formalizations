import AddrLayout
namespace GraphRegularity.Gate.Addr
open Machine
variable {n w k : ℕ} {r : Bank} {e : Env} {d : Data n}
structure Ready (n : ℕ) (r : Bank) : Prop where
  hn : r .size = n
  ht : r .tmp = 0
  hp : r .ptr = 0
theorem Ready.set (h : Ready n r) (z : Reg) (v : ℕ) (a : z ≠ .size)
    (b : z ≠ .tmp) (c : z ≠ .ptr) : Ready n (put r z v) :=
  ⟨by simp [put,Ne.symm a,h.hn],by simp [put,Ne.symm b,h.ht],by simp [put,Ne.symm c,h.hp]⟩
structure Ref (r : Bank) (z : Reg) (i : Fin n) : Prop where
  val : r z = i.val
  ok : z ≠ .ptr
  free : z ≠ .tmp
def base : ℕ → Cmd
  | 0 => .bump ⋉ .bump
  | j+1 => base j ⋉ .add .size .ptr
def baseTime (n t : ℕ) := 3+t*(addCost n+1)
theorem baseT (h : Ready n r) (t : ℕ) :
    Offset r (base t) (baseTime n t) (2+t*n) := by
  induction t with
  | zero => simp only [base,baseTime,zero_mul,add_zero]; exact (bump r).seq (bump r)
  | succ t ih =>
    have p := plus r .size (by decide)
    rw [h.hn] at p
    rw [show baseTime n (t+1) = baseTime n t+addCost n+1 by unfold baseTime; ring,
      show 2+(t+1)*n = (2+t*n)+n by ring]
    exact ih.seq p

def getV (t : ℕ) (z : Reg) := (base t ⋉ .add z .ptr) ⋉ .load
def getM (u v : Reg) := (base 5 ⋉ scale u ⋉ .add v .ptr) ⋉ .load
def zero := Cmd.loop .tmp .bump ⋉ .load
def one := Cmd.bump ⋉ .load
def span (n : ℕ) := 2+((5+n)*n+n)
def cap (n w : ℕ) := baseTime n 5+(scaleTime n n+addCost n+1)+1+readTime w (span n)+1

theorem capped {a : Cmd} {p : ℕ} {x : ℚ} (h : Ready n r)
    (hm : e.mem = table w (cells d)) (o : Offset r a k p) (q : At (cells d) p x)
    (ht : k ≤ baseTime n 5+(scaleTime n n+addCost n+1)+1) (hs : p ≤ span n) :
    Builds r e w (a ⋉ .load) (cap n w) (.lit x) := by
  obtain ⟨g,rfl⟩ := List.getElem?_eq_some_iff.mp q
  apply (literal h.hp hm o g).mono
  unfold cap readTime readCost
  gcongr
theorem zeroT (h : Ready n r) (hm : e.mem = table w (cells d)) :
    Builds r e w zero (cap n w) (.lit 0) := by
  have p : Offset r (.loop .tmp .bump) 1 0 := by
    intro f s t c
    exact .one (by simp [step,put,h.ht])
  exact capped h hm p rfl (by omega) (Nat.zero_le _)
theorem oneT (h : Ready n r) (hm : e.mem = table w (cells d)) :
    Builds r e w one (cap n w) (.lit 1) :=
  capped h hm (bump r) rfl (by omega) (by unfold span; omega)

theorem vectorT {t : ℕ} {v : DistQ n} {z : Reg} {i : Fin n} (h : Ready n r)
    (hm : e.mem = table w (cells d)) (a : At (rows d) t v) (ht : t ≤ 5) (g : Ref r z i) :
    Builds r e w (getV t z) (cap n w) (.lit (v i)) := by
  have m := (baseT h t).seq (plus r z g.ok)
  rw [g.val,add_assoc 2] at m
  apply capped h hm m (cell d a i)
  · have b : baseTime n t ≤ baseTime n 5 := by unfold baseTime; gcongr
    have c : addCost i.val ≤ addCost n := by unfold addCost; gcongr <;> omega
    omega
  · unfold span
    gcongr <;> omega
theorem matrixT {u v : Reg} {i j : Fin n} (h : Ready n r)
    (hm : e.mem = table w (cells d)) (a : Ref r u i) (b : Ref r v j) :
    Builds r e w (getM u v) (cap n w) (.lit (d.M (i,j))) := by
  have m := (baseT h 5).seq ((scaled r u a.ok a.free h.ht).seq (plus r v b.ok))
  rw [a.val,b.val,h.hn,show (2+5*n)+(i.val*n+j.val) = 2+((5+i.val)*n+j.val) by ring] at m
  apply capped h hm m (mat d i j)
  · unfold scaleTime addCost loopTime
    gcongr <;> omega
  · unfold span
    gcongr <;> omega
end GraphRegularity.Gate.Addr
