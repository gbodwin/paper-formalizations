prelude
import BridgeLaw
namespace WalkMix
open LocalGraph JointCover Fabric Coins
variable {n N b u k m B d D t : Nat} {f : State n} {x y : V n} {a : Banks n}

theorem advance (r : Regular f d D) (s : Scale f B) (y : V n) (t : Nat)
    {l : List (V n)} (nd' : l.Nodup) (hs : ∀ z ∈ l, z ∈ adj f x) :
    B * mass l (arrivals f B y t) ≤ D * arrivals f B y (t+1) x := by
  have h := charge hs (oneHit nd') (arrivals f B y t)
  rw [Nat.mul_one] at h
  rw [forward,act]
  apply Nat.le_trans (Nat.mul_le_mul_left B h)
  rw [← clear_den s]
  exact Nat.mul_le_mul_right _ (r.high x)

theorem last_step (r : Regular f d D) (s : Scale f B) (hy : y ∈ adj f x) :
    B ≤ D * arrivals f B y 1 x := by
  have he : ∀ z ∈ [y], z ∈ adj f x := by simpa using hy
  simpa [start,hit] using advance r s y 0 (by simp) he

def middle (f : State n) (a : Banks n) (i : V n) :=
  a.2.filter fun j => test (i,j) f

theorem total (f : State n) (a : Banks n) :
    points (pool a) test f = mass a.1 (fun i => (middle f a i).length) := by
  unfold points pool
  rw [← Nat.mul_one (List.filter _ _).length,← mconst,Moving.portion,mjoin]
  apply Host.list_congr
  intro i _
  rw [mapMass,middle,← Nat.mul_one (List.filter _ _).length,← mconst,Moving.portion]

theorem two_steps (r : Regular f d D) (s : Scale f B) (h : Split f u x y a)
    (i : V n) (hi : i ∈ a.1) :
    B^2*(middle f a i).length ≤ D^2*arrivals f B y 2 i := by
  have hs (j) (hj : j ∈ middle f a i) : j ∈ adj f i := by
    obtain ⟨he,hf⟩ := List.mem_filter.mp hj
    exact (neighbors _ _ _).mpr ⟨fun hh => (h.sink _ he).2.2 (hh ▸ hi),hf⟩
  have hh : mass (middle f a i) (fun _ => B) ≤ D*mass (middle f a i) (arrivals f B y 1) := by
    rw [← left]
    exact mono fun j hj => last_step r s (sym (h.sink _ (List.mem_filter.mp hj).1).1)
  rw [mconst] at hh
  have ha := advance r s y 1 (h.right.filter _) hs
  calc
    _ = B * ((middle f a i).length * B) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ B * (D * _) := Nat.mul_le_mul_left B hh
    _ = D * (B * _) := by rw [Nat.mul_left_comm]; rfl
    _ ≤ D * (D * _) := Nat.mul_le_mul_left D ha
    _ = _ := by rw [Nat.pow_two,Nat.mul_assoc]

theorem three_steps (r : Regular f d D) (s : Scale f B) (h : Split f u x y a) :
    B^3*points (pool a) test f ≤ D^3*arrivals f B y 3 x := by
  have ha := advance r s y 2 h.left (fun i hi => (h.source i hi).1)
  have hh := mono (xs := a.1) (fun i hi => two_steps r s h i hi)
  rw [left,left] at hh
  rw [total,Nat.pow_succ B,Nat.pow_succ D,Nat.mul_comm (B^2),Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ha
theorem comparison (h : Range n b u k m) : (41*u)^3 ≤ 34461*n*m := by
  rw [Nat.mul_pow,Nat.pow_succ u,Nat.pow_two u]
  calc
    _ ≤ 41^3 * (8*b*m*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right u h.compare)
    _ = (41^3*8)*(b*u*m) := by ac_rfl
    _ ≤ (34461*16)*(b*u*m) := Nat.mul_le_mul_right _ (by decide)
    _ = 34461*(16*b*u)*m := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := h.low; omega))

theorem adequate (h : Range n b u k m) (g : Good f u m) (s : Scale f B) :
    Enough f B 3 34461 := by
  apply many
  intro x y
  have hh := three_steps g.reg s (divide g.reg x y)
  apply Nat.le_of_mul_le_mul_right _ (Nat.lt_of_lt_of_le h.kp h.middle)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (g.join x y))
  apply Nat.le_trans hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ (comparison h))
  exact Nat.le_of_eq (by ac_rfl)

theorem lemma_B_1 (h : Range n b u k m) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k) :
    Lottery.safe (samples n b) (fun f =>
      (∀ x, 4*u ≤ load id (graph f) x ∧ load id (graph f) x ≤ 41*u) ∧
      RoutesAll f (41*u) 3 34461) (N^6) := by
  have he := global_bound h hn hk
  refine ⟨he.1,Nat.le_trans (Nat.mul_le_mul_right _ ?_) he.2⟩
  apply mono
  intro f _
  by_cases hg : Good f u m
  · obtain ⟨B,s⟩ := scale_exists hg.reg
    have hl (x : V n) : 4*u ≤ load id (graph f) x ∧ load id (graph f) x ≤ 41*u := by
      rw [valence]; exact ⟨hg.reg.low _,hg.reg.high _⟩
    have hr := universal (by have := h.low; omega) hg.reg s (adequate h hg s)
    simp [hl,hr]
  · rw [Sample.yes hg]
    unfold Sample.bit
    split <;> omega
end WalkMix
