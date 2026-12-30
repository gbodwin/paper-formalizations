import OriginFreedom
set_option autoImplicit false
namespace Bridge.Clean.Origin.Fork
variable {t i j q r x y k : Nat}

def place (t q i : Nat) := if i=len t then size t+q else point t q i
def graph (t x y : Nat) :=
  ∃ q i, q<3 ∧ i<len t ∧ place t q i=x ∧ place t q (i+1)=y
def live (t x : Nat) := x≤8+2*t ∨ size t ≤ x
def solution (t x y : Nat) := graph t x y ∧ live t x ∧ live t y

inductive Reach (G : Nat → Nat → Prop) (x : Nat) : Nat → Prop where
  | start : Reach G x x
  | step {y z : Nat} : Reach G x y → G y z → Reach G x z

theorem chain {G : Nat → Nat → Prop} (u : Nat → Nat)
    (a : ∀ i, i<k → G (u i) (u (i+1))) : Reach G (u 0) (u k) := by
  induction k with
  | zero => exact .start
  | succ k ih => exact .step (ih (fun i b => a i (by omega))) (a k (by omega))

theorem safe (p : q<2) (m : i≤len t) : live t (place t q i) := by
  by_cases e : i=len t
  · simp [place,e,live]
  have a := classify ((incidence (q:=q) (x:=point t q i) (t:=t)).mpr ⟨by omega,i,by omega,rfl⟩)
  simp only [place,e,ite_false]
  unfold live shape at *
  omega

theorem early (p : q<2) (m : i<len t) :
    solution t (place t q i) (place t q (i+1)) :=
  ⟨⟨q,i,by omega,m,rfl,rfl⟩,safe p (by omega),safe p m⟩

theorem serve (t q : Nat) (p : q<3) :
    Reach (solution t) (point t q 0) (size t+q) := by
  by_cases u : q<2
  · have a := chain (k:=len t) (place t q) (fun _ m => early u m)
    simpa [place,len] using a
  rw [show q=2 by omega]
  have a : solution t (point t 2 0) 0 := by
    refine ⟨⟨2,0,by decide,by unfold len;omega,?_,?_⟩,?_,?_⟩ <;>
      simp [live,point,place,len] <;> grind
  have b : solution t 0 1 := by
    have b := early (q:=0) (i:=t+3) (t:=t) (by decide) (by unfold len;omega)
    simp [place,len,point] at b
    grind
  have c : solution t 1 2 := by
    have c := early (q:=1) (i:=t+3) (t:=t) (by decide) (by unfold len;omega)
    simp [place,len,point] at c
    exact c
  have d : solution t 2 3 := by
    have d := early (q:=0) (i:=t+1) (t:=t) (by decide) (by unfold len;omega)
    simp [place,len,point] at d
    grind
  have e : solution t 3 (size t+2) := by
    refine ⟨⟨2,t+4,by decide,by unfold len;omega,?_,?_⟩,?_,?_⟩ <;>
      simp [live,point,place,len] <;> grind
  exact .step (.step (.step (.step (.step .start a) b) c) d) e

theorem firstOnly (m : i+1<len t) (e : solution t (point t 2 i) (point t 2 (i+1))) :
    i=0 := by
  have a := e.2.1
  have b := e.2.2
  unfold live point size at a b
  unfold len at m
  grind

def Segment (t i k : Nat) :=
  i+k < len t ∧ ∀ j, i≤j → j<i+k → solution t (point t 2 j) (point t 2 (j+1))

theorem tiny (a : Segment t i k) : k≤1 := by
  obtain ⟨m,h⟩ := a
  by_cases b : k≤1
  · exact b
  have := firstOnly (by omega) (h (i+1) (by omega) (by omega))
  omega

end Bridge.Clean.Origin.Fork
