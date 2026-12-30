import Segments
set_option autoImplicit false
namespace Bridge.Clean.Time.Trace
open Dye
variable {X Y P : Type} {s : List X}

variable {a R : Mat X} {n i j k : Nat}

def loops (s : List X) (a : Mat X) (n : Nat) (f : Seq X → Nat) :=
  total s (fun x => sumPath s a n x x f)

theorem loopTotal (l : List X) (a : Mat X) (hn : 0<n) (u : List Y) (f : Seq X → Y → Nat) :
    loops l a n (fun v => total u (f v)) =
    total u (fun i => loops l a n (fun v => f v i)) := by
  unfold loops
  simp only [pathSum l a hn _ _ u f]; rw [swap]

theorem markZero (l : List X) (m : Sym a) (R : Mat X) (hj : 0<j) (hn : 0<n) :
    loops l a (j+n) (fun v => R (v 0) (v j)) = offset l a R (j+n) j := by
  apply Dye.eq
  intro x _
  rw [markedPath l a R _ _ hj hn]
  apply Dye.eq
  intro z _
  rw [m.powAll l n z x,show j+n-j=n by omega,Nat.mul_assoc]

theorem markPos (l : List X) (m : Sym a) (R : Mat X) (hi : 0<i) (hj : 0<j) (hn : 0<n) :
    loops l a (i+(j+n)) (fun v => R (v i) (v (i+j))) =
      offset l a R (i+(j+n)) j := by
  have eq : ∀ x, sumPath l a (i+(j+n)) x x (fun v => R (v i) (v (i+j))) =
      total l (fun y => pow l a i x y * total l
        (fun z => pow l a j y z * (pow l a n z x * R y z))) := by
    intro x
    apply Eq.trans (skip l a hi (show 0<j+n by omega) x x (fun v => R (v 0) (v j)))
    simp only [markedPath l a R _ _ hj hn]
  unfold loops
  simp only [eq,← scale]
  rw [swap]
  apply Dye.eq; intro y _
  rw [swap]
  apply Dye.eq; intro z _
  have h := congrFun (congrFun (combine l a hi hn) y) z
  rw [show i+(j+n)-j=i+n by omega,← h]
  unfold mul
  rw [← scale,← scaleR]
  apply Dye.eq; intro x _
  rw [m.powAll l i x y,m.powAll l n z x]; ac_rfl

theorem mark (l : List X) (m : Sym a) (R : Mat X) (hj : 0<j) (hn : i+j<n) :
    loops l a n (fun v => R (v i) (v (i+j))) = offset l a R n j := by
  by_cases e : i=0
  · subst i; rw [Nat.zero_add] at hn ⊢
    have := markZero l m R hj (by omega : 0<n-j)
    rw [show j+(n-j)=n by omega] at this
    exact this
  have := markPos l m R (show 0<i by omega) hj (by omega : 0<n-(i+j))
  rw [show i+(j+(n-(i+j)))=n by omega] at this
  exact this

def advance (n i j : Nat) := if i+j<n then i+j else i+j-n

theorem wrap (l : List X) (m : Sym a) (r : Sym R) (hi : i<n) (hj : 0<j) (hj' : j<n) :
    loops l a n (fun v => R (v i) (v (advance n i j))) = offset l a R n j := by
  unfold advance; split
  · next lt => exact mark l m R hj lt
  next ge =>
    have x := mark (i := i+j-n) l m R (show 0<n-j by omega) (show i+j-n+(n-j)<n by omega)
    rw [show i+j-n+(n-j)=i by omega,← flipOffset _ _ _ (Nat.le_of_lt hj')] at x
    exact Eq.trans (congrArg (loops l a n) (funext fun v => r (v i) (v (i+j-n)))) x

def score (R : Mat X) (n : Nat) (v : Seq X) (i : Nat) :=
  total (List.range (n-1)) (fun j => R (v i) (v (advance n i (j+1))))

def clash (R : Mat X) (n : Nat) (v : Seq X) :=
  ∃ i j, i<j ∧ j<n ∧ 0<R (v i) (v j)

theorem paid {v : Seq X} (r : Sym R) (z : clash R n v) :
    2 ≤ total (List.range n) (score R n v) := by
  obtain ⟨i,j,lt,le,p⟩ := z
  have left : 1 ≤ score R n v i := by
    apply Nat.le_trans _ (lower (g := fun a => R (v i) (v (advance n i (a+1))))
      (List.mem_range.mpr (show j-i-1<n-1 by omega)))
    rw [show advance n i (j-i-1+1)=j by unfold advance; split <;> omega]
    exact p
  have right : 1 ≤ score R n v j := by
    apply Nat.le_trans _ (lower (g := fun a => R (v j) (v (advance n j (a+1))))
      (List.mem_range.mpr (show n+i-j-1<n-1 by omega)))
    rw [show advance n j (n+i-j-1+1)=i by unfold advance; split <;> omega,r]
    exact p
  let f := fun t => flag (t=i)*1 + flag (t=j)*1
  have h : total (List.range n) f = 2 := by
    unfold f
    rw [add,onlyOne (List.mem_range.mpr (show i<n by omega)) List.nodup_range (fun _ => 1),
      onlyOne (List.mem_range.mpr le) List.nodup_range (fun _ => 1)]
  rw [← h]
  apply mon
  intro x _
  by_cases e : x=i
  · subst x; simpa [f,flag,Nat.ne_of_lt lt] using left
  by_cases q : x=j
  · subst x; simpa [f,flag,e] using right
  simp [f,flag,e,q]

def noClean (a R : Mat X) (k : Nat) :=
  ∀ n, 4 ≤ n → n ≤ k → ∀ x v, runs a n x x v → clash R n v

theorem charge (l : List X) (m : Sym a) (r : Sym R) (b : noClean a R k)
    (hi : 2 ≤ i) (hk : 2*i ≤ k) :
    tr l a (2*i) ≤ i*total (List.range (2*i-1)) (fun j => offset l a R (2*i) (j+1)) := by
  have pos : 0<2*i := by omega
  have le : loops l a (2*i) (fun _ => 2) ≤ loops l a (2*i)
      (fun v => total (List.range (2*i)) (score R (2*i) v)) :=
    mon (fun _ _ => pathLe l pos (fun v h => paid r (b _ (by omega) hk _ v h)))
  have val : loops l a (2*i) (fun _ => 2) = 2*tr l a (2*i) := by
    unfold loops tr; simp only [pathConst _ _ pos,Nat.mul_comm _ 2,scale]
  have part : ∀ t ∈ List.range (2*i), loops l a (2*i) (fun v => score R (2*i) v t) =
      total (List.range (2*i-1)) (fun j => offset l a R (2*i) (j+1)) := by
    intro t mem
    unfold score
    rw [loopTotal l a pos _ (fun v j => R (v t) (v (advance (2*i) t (j+1))))]
    apply Dye.eq
    intro j mj
    exact wrap l m r (List.mem_range.mp mem) (by omega) (by have := List.mem_range.mp mj; omega)
  rw [val,loopTotal l a pos _ (score R (2*i)),Dye.eq part,Dye.const,List.length_range,
    Nat.mul_assoc] at le
  omega
end Bridge.Clean.Time.Trace
