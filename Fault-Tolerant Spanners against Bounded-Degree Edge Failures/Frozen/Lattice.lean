prelude
import ScalarMoment
namespace Sharp
open TraceBound LocalGraph JointCover
variable {n : Nat}

def wt (u : Vec n) := mass (vs n) fun i => sq (u i)
theorem cast_wt (u : Vec n) : (wt u : Int) = dot u u := by
  rw [wt,TraceBound.cast]
  exact congrZ fun _ _ => Int.natAbs_mul_self
theorem cast_sq (x : Int) : (sq x : Int) = x*x := Int.natAbs_mul_self
theorem cauchy (u v : Vec n) : sq (dot u v) ≤ wt u * wt v := by
  rw [← Int.ofNat_le,cast_sq,Int.natCast_mul,cast_wt,cast_wt];exact cs _ _
theorem sq_mul (x y : Int) : sq (x*y) = sq x*sq y := by
  unfold sq;rw [Int.natAbs_mul];ac_rfl
theorem sq_nat (t : Nat) : sq t = t*t := by simp [sq]
theorem triangle_sq (x y : Int) : sq (x+y) ≤ 2*(sq x+sq y) := by
  rw [← Int.ofNat_le,Int.natCast_mul,Int.natCast_add,cast_sq,cast_sq,cast_sq]
  have h : (2 : Nat)*(x*x+y*y : Int) = (x+y)*(x+y)+(x-y)*(x-y) := by grind
  rw [h];exact Int.le_add_of_nonneg_right (square _)
theorem wt_zero {u : Vec n} (h : wt u = 0) : u = fun _ => 0 := by
  funext x
  have hs : sq (u x) ≤ wt u := summand (mem x) (fun i => sq (u i))
  by_cases he : u x = 0
  · exact he
  · have hp : 0 < sq (u x) := Nat.mul_pos (Int.natAbs_pos.mpr he) (Int.natAbs_pos.mpr he)
    omega
def bump (x : V n) (t : Int) (u : Vec n) : Vec n :=
  fun y => if x = y then u y + t else u y
def box : Nat → List (V n) → List (Vec n)
  | 0,_ => [fun _ => 0]
  | _+1,[] => [fun _ => 0]
  | k+1,x::l => box k l ++ (box k (x::l)).map (bump x 1) ++ (box k (x::l)).map (bump x (-1))

theorem cardinal (k : Nat) (l : List (V n)) : (box k l).length ≤ 3^k := by
  induction k generalizing l with
  | zero => simp [box]
  | succ k ih =>
    cases l with
    | nil => simp only [box,List.length_singleton];exact Nat.pow_pos (by decide)
    | cons x l =>
      rw [box,List.length_append,List.length_append,List.length_map,List.length_map,Nat.pow_succ]
      have := ih l;have := ih (x::l);omega

def cost (l : List (V n)) (u : Vec n) := l.length + mass l (fun x => (u x).natAbs)

theorem included (k : Nat) (l : List (V n)) (u : Vec n) (hd : l.Nodup)
    (hu : ∀ z, z ∉ l → u z = 0) (hk : cost l u ≤ k) : u ∈ box k l := by
  induction k generalizing u l with
  | zero =>
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by unfold cost at hk;omega)
    subst l;exact List.mem_singleton.mpr (funext fun x => hu x (by simp))
  | succ k ih =>
    cases l with
    | nil => exact List.mem_singleton.mpr (funext fun x => hu x (by simp))
    | cons x l =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp hd
      simp only [cost,List.length_cons,mcons] at hk
      rw [box,List.mem_append,List.mem_append]
      by_cases h : u x = 0
      · left;left
        apply ih l u hl
        · intro z hz; by_cases he : z = x
          · rw [he,h]
          · exact hu _ (by simp [he,hz])
        · unfold cost;omega
      let d : Int := if 0 < u x then 1 else -1
      let v := bump x (-d) u
      have hv (z) (hz : z ∈ l) : v z = u z := by
        have ne : x ≠ z := fun he => hx (he ▸ hz)
        simp [v,bump,ne]
      have hc : cost (x::l) v ≤ k := by
        have eq : mass l (fun z => (v z).natAbs) = mass l (fun z => (u z).natAbs) :=
          Host.list_congr fun z hz => congrArg Int.natAbs (hv z hz)
        rw [cost,List.length_cons,mcons,eq]
        simp only [v,bump,↓reduceIte,d];split <;> omega
      have hm : v ∈ box k (x::l) := ih _ _ hd (fun z hz => by
        have ne : x ≠ z := fun he => hz (he ▸ List.mem_cons_self)
        simp [v,bump,ne,hu z hz]) hc
      have he : bump x d v = u := by funext z;simp [bump,v];split <;> omega
      have hh := List.mem_map.mpr ⟨v,hm,he⟩
      by_cases ht : 0 < u x
      · left;right;simpa [d,ht] using hh
      · right;simpa [d,ht] using hh
def net (n : Nat) := (box (129*n) (vs n)).filter fun v => decide (wt v ≤ 16384*n)
theorem cover (u : Vec n) (h : wt u ≤ 16384*n) : u ∈ net n := by
  refine List.mem_filter.mpr ⟨included _ _ _ (nd _) (fun z hz => False.elim (hz (mem z))) ?_,
    decide_eq_true h⟩
  let v : Vec n := fun x => ↑(u x).natAbs
  have he : wt v = wt u := by simp [wt,v,sq]
  let w : Vec n := fun _ => 1
  have hw : wt w = n := by simp [wt,w,sq,mconst]
  have hg : dot v w = ↑(mass (vs n) (fun x => (u x).natAbs)) := by
    rw [TraceBound.cast];simp [dot,v,w]
  have hh := cauchy v w
  rw [he,hw,hg,sq_nat] at hh
  have hl : mass (vs n) (fun x => (u x).natAbs) ≤ 128*n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.pow_two,Nat.pow_two]
    apply Nat.le_trans hh
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    exact Nat.le_of_eq (by rw [show 16384=128*128 by decide];ac_rfl)
  rw [cost,LocalGraph.size,show 129*n=n+128*n by omega];exact Nat.add_le_add_left hl _

theorem net_size (n : Nat) : (net n).length ≤ 3^(129*n) :=
  Nat.le_trans (List.length_filter_le _ _) (cardinal _ _)
end Sharp
