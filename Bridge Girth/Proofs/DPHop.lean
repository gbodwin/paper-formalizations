import DPRefine
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {s : Scale R} {h : Nat}

/-- It suffices to test the universal exact-hopset promise on positive graphs. -/
def ExactBound (s : Scale R) (n p h : Nat) :=
  ∀ (G : Arcs) (f : Nat × Nat → R), G.Nodup → Within G (List.range n) →
    Positive (prices s f) G →
      ∃ S, S.length ≤ p ∧ Hopset (prices s f) G S h

theorem positiveBound (u : DenseScale s) (g : ExactBound s n p h) (hn : 2≤n) :
    1≤h := by
  obtain ⟨a,t⟩ := u.unit
  obtain ⟨S,_,b⟩ := g [(0,1)] (fun _ => a) (by decide) (by
    intro e i;obtain rfl := List.mem_singleton.mp i
    simp;omega) (by
      intro _ _ k
      change s.le (s.add a s.zero) s.zero at k
      rw [u.comm,s.left] at k
      exact t k)
  obtain ⟨_,k,_,r,j⟩ := b (x:=0) (y:=1) (l:=[(0,1)]) (.step (by decide) (.nil 1))
  cases r <;> omega

theorem hopUniform (u : DenseScale s) (g : ExactBound s n p h) :
    Uniform s (nonnegative s) n p (p*(h+1) + p*h) := by
  intro G D f nd _ a _ size nn
  obtain ⟨w,pos,r⟩ := refinePrices (f:=f) (G:=G) u nn
  obtain ⟨S,i,j⟩ := g G w nd a pos
  obtain ⟨H,b,c,d⟩ := fromHopset nd pos j D
  rw [size] at d
  exact ⟨H,b,r _ _ b c,Nat.le_trans d (Nat.add_le_add_right (Nat.mul_le_mul_right _ i) _)⟩

/-- First inequality following Definition 20 in v4, with explicit constants. -/
theorem dpFromEH (u : DenseScale s) (g : ExactBound s n p h)
    (dp : DP s (nonnegative s) n p k) : k ≤ 2*(p*h) + p := by
  have t := dp.2 _ (hopUniform u g)
  rw [Nat.mul_succ] at t
  omega

theorem before49 (u : DenseScale s) (g : ExactBound s n p h)
    (dp : DP s (nonnegative s) n p k) (hn : 2 ≤ n) : k ≤ 3*(p*h) := by
  have i := Nat.mul_le_mul_left p (positiveBound u g hn)
  rw [Nat.mul_one] at i
  have j := dpFromEH u g dp
  omega

end Bridge.Clean.Distance
