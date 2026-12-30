import Hierarchy.HopScore
set_option autoImplicit false
namespace Hierarchy.Hop.Layer
noncomputable section
open scoped Classical
variable {P S X : Type} {r : ℕ} (F : Frame P S X r)
abbrev Node (X : Type) (r : ℕ) := Fin (r+1) × X
abbrev Pair (S P : Type) := S × (Bool → P)

def level (v : Node X r) := v.1.val
def port (r : ℕ) (b : Bool) (x : X) : Node X r :=
  (⟨if b then r else 0, by split <;> omega⟩,x)
def ask (q : Pair S P) (b : Bool) := F.pos q.1 q.2 (if b then r else 0)
def edge (x y : Node X r) :=
  y.1.val = x.1.val + 1 ∧ ∃ p, F.valid x.1 x.2 p ∧ F.next x.1 x.2 p = y.2
def bonus (q : Pair S P) (x : Node X r) := tag F q.1 q.2 x.1 x.2 r x.1

theorem bound (q : Pair S P) (x : Node X r) : bonus F q x ≤ r :=
  tag_le F _ _ _ _ (by omega)

theorem climb (q : Pair S P) {x y : Node X r} (e : edge F x y) :
    desc F q.1 q.2 x.1 x.2 y.1 y.2 := by
  obtain ⟨h,p,ok,hm⟩ := e
  rw [h, ← hm]
  exact desc.next F _ _ (by omega) ok

theorem flat (q : Pair S P) {x y : Node X r} {n : ℕ} (w : Trek (edge F) level x y n)
    (hn : n = 0) : desc F q.1 q.2 x.1 x.2 y.1 y.2 := by
  induction w with
  | nil => exact desc.refl _ _ _ _ _
  | up e => exact climb _ _ e
  | down e => unfold level at hn; have := e.1; omega
  | join _ _ ih jh => exact desc.trans F (ih (by omega)) (jh (by omega))

theorem pack (x y : Node X r) (n : ℕ) (w : Trek (edge F) level x y n) :
    covered r 1 (bonus F) x y n := by
  have fixed (q : Pair S P) (h : ¬cheap r 1 (bonus F) q x y n) :
      x.2 = F.pos q.1 q.2 x.1 ∧ y.2 = F.pos q.1 q.2 y.1 ∧ x.1.val+2 ≤ y.1.val := by
    unfold cheap at h
    have hn : n = 0 := by
      by_contra hn
      have := Nat.le_mul_of_pos_right r (show 0 < n by omega)
      have := bound F q y
      omega
    have he := pin F (show x.1.val ≤ r by omega) (show y.1.val ≤ r by omega)
      (show y.1.val ≤ r by omega) (flat F q w hn) (z := x.1.val)
      (show bonus F q x < bonus F q y by omega)
    refine ⟨he.1,he.2,?_⟩
    simp [bonus,tag,he.1,he.2] at h
    omega
  apply sparse_gain (by decide)
  intro p q hp hq
  obtain ⟨a,b,t⟩ := fixed p hp
  obtain ⟨c,d,_⟩ := fixed q hq
  have h := Shortcut.rigidity F t (by omega) (a.symm.trans c) (b.symm.trans d)
  exact Prod.ext h.1 h.2

def base (hr : 2 ≤ r) : Net X (Pair S P) (Node X r) r r r 1 where
  port := port r
  ask := ask F
  inject := fun _ _ e => identify F hr (ask := id) Function.injective_id e
  edge := edge F
  level := level
  bonus := bonus F
  bounded _ := by unfold level; omega
  ends _ _ := rfl
  rises _ _ e := by unfold level; have := e.1; omega
  route q := by
    let f : ℕ → Node X r := fun i => (⟨min i r,by omega⟩, F.pos q.1 q.2 i)
    have w : Walk (edge F) (f 0) (f r) r := by
      apply walk_line
      intro i hi
      simp only [edge,f,min_eq_left hi.le,min_eq_left (show i+1 ≤ r from hi)]
      exact ⟨trivial,_, F.follows _ _ _ hi⟩
    exact ⟨r,by simpa [port,ask,f] using w⟩
  cap := bound F
  atEnds q b := by simp [bonus,tag,port,ask]
  unit q x y e := by
    have hx := bound F q x
    have h := e.1
    have hd : level y - level x = 1 := by unfold level; omega
    rw [hd,mul_one]
    refine ⟨?_,by omega⟩
    by_contra! g
    obtain ⟨ex,ey⟩ := pin F (by omega) (by omega) (show y.1.val ≤ r by omega)
      (climb F q e) (z := x.1.val) (show bonus F q x < bonus F q y by omega)
    simp [bonus,tag,ex,ey] at g
    omega
  pack := pack F
end
end Hierarchy.Hop.Layer
