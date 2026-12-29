prelude
import Balance
namespace WalkMix
open LocalGraph JointCover Fabric
variable {n B d D : Nat} {f : State n}
abbrev Entry (n : Nat) := V n × List (E n)
def add (x y : V n) (a : Entry n) : Entry n := (a.1, key x y :: a.2)
def paths (f : State n) (B : Nat) : Nat → V n → List (Entry n)
  | 0,x => [(x,[])]
  | t+1,x => (step f B x).flatMap fun y => (paths f B t y).map (add x y)

theorem length (s : Scale f B) (t : Nat) (x : V n) : (paths f B t x).length = B^t := by
  induction t generalizing x with
  | zero => simp [paths]
  | succ t ih =>
    rw [paths,List.length_flatMap]
    simpa [mass,ih,size s,Nat.pow_succ,Nat.mul_comm] using mconst (step f B x) (B^t)

theorem valid (t : Nat) (x : V n) (a : Entry n) (ha : a ∈ paths f B t x) :
    Connects id (graph f) t (x,a.1) a.2 := by
  induction t generalizing a x with
  | zero =>
    rw [paths,List.mem_singleton] at ha
    subst a; exact ⟨.stay _,Nat.le_refl _,by simp⟩
  | succ t ih =>
    rw [paths] at ha
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨ht,hl,hs⟩ := ih y z hz
    refine ⟨.join (link x y) ht,Nat.succ_le_succ hl,?_⟩
    intro e he
    exact (List.mem_cons.mp he).elim (fun eq => eq.symm ▸ legal hy) (hs e)

def arrivals (f : State n) (B : Nat) (y : V n) (t : Nat) (x : V n) :=
  mass (paths f B t x) (fun a => hit y a.1)
def useCount (f : State n) (B : Nat) (e : E n) (t : Nat) (x : V n) :=
  mass (paths f B t x) (fun a => mass a.2 (hit e))

theorem forward (f : State n) (B : Nat) (y : V n) (t : Nat) :
    arrivals f B y (t+1) = act f B (arrivals f B y t) := by
  funext x; simp only [arrivals,paths,mjoin,mapMass,act,add]; rfl
theorem start (f : State n) (B : Nat) (y : V n) :
    arrivals f B y 0 = hit y := by
  funext x; simp [arrivals,paths]

theorem stationary (s : Scale f B) (y : V n) (t : Nat) :
    weighted f (arrivals f B y t) = B^t * deg f y := by
  induction t with
  | zero =>
    rw [start,Nat.pow_zero,Nat.one_mul,weighted]
    rw [← diagonal y (deg f)]
    apply Host.list_congr
    intro z _
    by_cases he : z = y <;> simp [hit,he,Ne.symm]
  | succ t ih =>
    rw [forward,invariant s,ih,Nat.pow_succ]
    ac_rfl

theorem edge_once (f : State n) (e : E n) :
    mass (vs n) (fun x => mass (adj f x) (fun y => hit e (key x y))) ≤ 2 := by
  have h (x : V n) : mass (adj f x) (fun y => hit e (key x y)) ≤ hit e.1 x + hit e.2 x := by
    have hd : (adj f x).Nodup := (row_nd _).filter _
    have hh := charge (fun y (_ : y ∈ adj f x) => mem y) (oneHit hd)
      (fun y => hit e (key y x))
    rw [Nat.mul_one] at hh
    apply Nat.le_trans _ (Nat.le_trans hh (count_key x e))
    exact mono fun y _ => Nat.le_of_eq (congrArg (hit e) (commute x y))
  exact Nat.le_trans (mono fun x _ => h x)
    (by rw [mplus]; exact Nat.add_le_add (oneHit (nd _) _) (oneHit (nd _) _))

theorem head_use (s : Scale f B) (e : E n) :
    weighted f (fun x => mass (step f B x) (fun y => hit e (key x y))) ≤ B*2 := by
  simp only [weighted,clear_den s,left]
  exact Nat.mul_le_mul_left _ (edge_once f e)

theorem total_use (s : Scale f B) (e : E n) (t : Nat) :
    weighted f (useCount f B e t) ≤ B^t * (2*t) := by
  induction t with
  | zero => simp [weighted,useCount,paths,mconst]
  | succ t ih =>
    let h := fun x => mass (step f B x) (fun y => hit e (key x y))
    have eq (x : V n) : useCount f B e (t+1) x =
        B^t * h x + act f B (useCount f B e t) x := by
      simp only [useCount,paths,mjoin,mapMass,add,mcons,mplus,mconst,length s,left,h,act]; rfl
    have eq' : weighted f (useCount f B e (t+1)) =
        weighted f h * B^t + weighted f (act f B (useCount f B e t)) := by
      simp only [weighted,eq,Nat.mul_add,mplus]
      rw [← mscale]
      exact congrArg (· + _) (Host.list_congr (fun x _ => by ac_rfl))
    rw [eq',invariant s]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (head_use s e))
      (Nat.mul_le_mul_left B ih))
    rw [Nat.pow_succ,Nat.mul_add 2,Nat.mul_one,Nat.mul_add,Nat.add_comm]
    exact Nat.le_of_eq (by ac_rfl)

theorem physical_budget (s : Scale f B) (r : Regular f d D) (e : E n) (t : Nat) :
    mass (vs n) (useCount f B e t)*d ≤ B^t*(2*t) := by
  apply Nat.le_trans _ (total_use s e t)
  rw [← mscale]
  exact mono fun x _ => by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (r.low x)
end WalkMix
