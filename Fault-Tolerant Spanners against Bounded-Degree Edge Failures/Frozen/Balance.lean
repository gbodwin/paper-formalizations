prelude
import TwoStage
namespace WalkMix
open LocalGraph JointCover Fabric
variable {n B d D : Nat} {f : State n} {X : Type}

def deg (f : State n) (x : V n) := (adj f x).length
def weighted (f : State n) (u : V n → Nat) := mass (vs n) fun x => deg f x * u x
def vol (f : State n) := mass (vs n) (deg f)

structure Regular (f : State n) (d D : Nat) : Prop where
  pos : 0 < d
  low : ∀ x, d ≤ deg f x
  high : ∀ x, deg f x ≤ D
  ratio : D ≤ 16*d

structure Scale (f : State n) (B : Nat) : Prop where
  pos : 0 < B
  exactDiv : ∀ x, (B / deg f x) * deg f x = B

theorem scale_exists (h : Regular f d D) : ∃ B, Scale f B := by
  have aux (l : List (V n)) : ∃ B, 0 < B ∧ ∀ x ∈ l, deg f x ∣ B := by
    induction l with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons a l ih =>
      obtain ⟨b,hb,hd⟩ := ih
      refine ⟨deg f a*b,Nat.mul_pos (Nat.lt_of_lt_of_le h.pos (h.low a)) hb,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (hd _ hx) _
  obtain ⟨b,hb,hd⟩ := aux (vs n)
  exact ⟨b,hb,fun x => Nat.div_mul_cancel (hd _ (mem _))⟩

def step (f : State n) (B : Nat) (x : V n) :=
  (List.range (B / deg f x)).flatMap fun _ => adj f x
def act (f : State n) (B : Nat) (u : V n → Nat) (x : V n) :=
  mass (step f B x) u

theorem size (h : Scale f B) (x : V n) : (step f B x).length = B := by
  rw [step,List.length_flatMap]
  change mass _ (fun _ => deg f x) = B
  rw [mconst,List.length_range,h.exactDiv]

theorem legal {x y : V n} (h : y ∈ step f B x) : key x y ∈ graph f := by
  obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp h
  exact exists_edge hy

theorem clear_den (h : Scale f B) (x : V n) (u : V n → Nat) :
    deg f x * mass (step f B x) u = B * mass (adj f x) u := by
  rw [step,mjoin,mconst,List.length_range,← Nat.mul_assoc,Nat.mul_comm (deg _ _),h.exactDiv]

theorem left (l : List X) (u : X → Nat) (c : Nat) :
    mass l (fun x => c * u x) = c * mass l u := by
  rw [Nat.mul_comm c,← mscale]
  exact Host.list_congr fun _ _ => Nat.mul_comm _ _

theorem diagonal (x : V n) (u : V n → Nat) :
    mass (vs n) (fun y => if x = y then u y else 0) = u x := by
  apply Nat.le_antisymm
  · apply one_owner (nd _) (j := x)
    · intro y _; by_cases he : x = y <;> simp [he]
    · intro y _ he; simp [he]
  · simpa using summand (mem x) (fun y => if x = y then u y else 0)

theorem distribute (l : List (V n)) (u : V n → Nat) :
    mass l u = mass (vs n) (fun y => mass l (hit y) * u y) := by
  have eq (y z : V n) : hit y z * u y = if z = y then u y else 0 := by
    by_cases he : z = y <;> simp [hit,he]
  simp only [← mscale,eq]
  rw [swapMass (vs n) l (fun y z => if z = y then u y else 0)]
  exact Host.list_congr fun x _ => (diagonal x u).symm

theorem columns (f : State n) (y : V n) :
    mass (vs n) (fun x => mass (adj f x) (hit y)) = deg f y := by
  have eq (x : V n) : mass (adj f x) (hit y) = mass (adj f y) (hit x) := by
    have aux {a b : V n} (h : a ∈ adj f b) : mass (adj f b) (hit a) = 1 :=
      Nat.le_antisymm (oneHit ((row_nd b).filter _) _)
        (by simpa [hit] using summand h (hit a))
    by_cases h : y ∈ adj f x
    · rw [aux h,aux (sym h)]
    · rw [Host.no_hit h,Host.no_hit (show x ∉ adj f y from fun e => h (sym e))]
  have hd := distribute (adj f y) (fun _ => 1)
  simpa only [mconst,Nat.mul_one,deg,eq] using hd.symm

theorem invariant (h : Scale f B) (u : V n → Nat) :
    weighted f (act f B u) = B * weighted f u := by
  unfold weighted act
  simp only [clear_den h,left]
  apply congrArg (B * ·)
  have hd (x : V n) := distribute (adj f x) u
  rw [Host.list_congr (fun x _ => hd x),
    swapMass (vs n) (vs n) (fun x y => mass (adj f x) (hit y)*u y)]
  simp only [mscale,columns]

theorem volume (h : Regular f d D) : vol f ≤ n*D := by
  have h' := mono (xs := vs n) (z := fun _ => D) (fun x _ => h.high x)
  rw [mconst,LocalGraph.size] at h'
  exact h'
end WalkMix
