import SubsetFT.Reduction
namespace SubsetFT.Slope
open Transfer
inductive V where
| rail (d : Nat)
| pt (d a : Nat)
deriving DecidableEq

def p (k : Nat) := k*k*k
def slot (k i j : Nat) := i*k+j
def stop (k : Nat) := 2*p k
def stepCost (j : Nat) := 1+j*j
def dist (k j : Nat) := k*stepCost j
def width (k : Nat) := dist k k+1
def gate (_k r : Nat) := 2*r+1
def start (k r : Nat) := (p k-r)*width k+stop k
def finish (k r : Nat) := (r+1)*width k
def total (k : Nat) := (p k+1)*width k+stop k

variable {k i j r b d a : Nat}

theorem small (hi : i < k*k) (hj : j < k) : slot k i j < p k := by
  have h := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at h
  unfold slot p;omega

theorem unique {i' j' : Nat} (hj : j < k) (hj' : j' < k)
    (e : slot k i j = slot k i' j') : i = i' ∧ j = j' := by
  have l : ∀ u v m l, m < k → slot k u m = slot k v l → v ≤ u := by
    intro u v m l h q
    apply Nat.le_of_not_gt
    intro lt
    have a := Nat.mul_le_mul_right k lt
    rw [Nat.succ_mul] at a
    unfold slot at q;omega
  have eq := Nat.le_antisymm (l _ _ _ _ hj' e.symm) (l _ _ _ _ hj e)
  subst i'; exact ⟨rfl,Nat.add_left_cancel e⟩

theorem sumCost (h : r < p k) : start k r+finish k r = total k := by
  unfold start finish total
  rw [Nat.add_right_comm,← Nat.add_mul,show p k-r+(r+1) = p k+1 by omega]

theorem gap (hj : j < k) : dist k j < width k := by
  have h := Nat.mul_le_mul (Nat.le_of_lt hj) (Nat.le_of_lt hj)
  unfold width dist stepCost
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left k (by omega))

theorem convex (b j : Nat) : j*b+j*b ≤ b*b+j*j ∧ (j*b+j*b = b*b+j*j → b = j) := by
  have f : ∀ x y : Nat, x < y → x*y+x*y < x*x+y*y := by
    intro x y h
    have d := Nat.mul_lt_mul_of_pos_right h (show 0 < y-x by omega)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at d
    omega
  rcases Nat.lt_trichotomy b j with h|h|h
  · have := f b j h
    rw [Nat.mul_comm j b];omega
  · subst j;omega
  have := f j b h;omega

def nodes (k : Nat) :=
  (List.range (stop k+1)).map V.rail ++
    (cross (List.range (k+1)) (List.range (2*(k*k)+1))).map fun t => V.pt t.1 t.2

def code (k : Nat) : Code V := ⟨nodes k,by simp [nodes];omega⟩
abbrev N (k : Nat) := (code k).nodes.length
abbrev key (k : Nat) := (code k).key

theorem count (k : Nat) :
    N k = stop k+1 + (k+1)*(2*(k*k)+1) := by simp [N,code,nodes,cross_len]

theorem railIn (h : a ≤ stop k) : V.rail a ∈ (code k).nodes := by
  simp [code,nodes,show a < stop k+1 by omega]

theorem ptIn (hi : i < k*k) (hj : j < k) (hd : d ≤ k) :
    V.pt d (i+d*j) ∈ (code k).nodes := by
  have l := Nat.mul_le_mul hd (Nat.le_of_lt hj)
  simp [code,nodes,cross_mem,show d < k+1 by omega,show i+d*j < 2*(k*k)+1 by omega]

inductive Arc (k : Nat) : V → V → Prop
| next (a : Nat) : Arc k (.rail a) (.rail (a+1))
| take (i j : Nat) (hi : i < k*k) (hj : j < k) :
    Arc k (.rail (2*slot k i j)) (.pt 0 i)
| slope (d a j : Nat) (h : j < k) : Arc k (.pt d a) (.pt (d+1) (a+j))
| back (i j : Nat) (hi : i < k*k) (hj : j < k) :
    Arc k (.pt k (i+k*j)) (.rail (2*slot k i j+2))

def price (k : Nat) : V → V → Nat
| .rail _, .rail _ => 1
| .rail r, .pt _ _ => start k (r/2)-r
| .pt _ a, .pt _ b => stepCost (b-a)
| .pt _ _, .rail r => finish k ((r-2)/2)+r

abbrev net (k : Nat) := (code k).graph (Arc k)
def w (k : Nat) : Cost (N k) Nat := fun i j => price k ((code k).read i) ((code k).read j)
abbrev src (k : Nat) := key k (.rail 0)
abbrev dst (k : Nat) := key k (.rail (stop k))
abbrev broken (k r : Nat) := Fault.vertex (key k (.rail (gate k r)))
abbrev damage (k r : Nat) := cut (net k) (broken k r)

theorem entry (h : r < p k) : 2*r < start k r := by
  unfold start stop;omega

theorem positive (k : Nat) : Positive (net k) (w k) := by
  have h : ∀ u v, Arc k u v → ¬price k u v ≤ 0 := by
    intro u v e
    cases e with
    | next => simp [price]
    | take i j hi hj => have := entry (small hi hj); simp [price]; omega
    | slope => simp [price,stepCost]
    | back => simp [price]
  exact fun _ _ e => h _ _ e.2.2
end SubsetFT.Slope
