import StrongDifference
set_option autoImplicit false
namespace Bridge.Clean.Strong.H30
abbrev Graph := List (Nat × Nat)
variable {n k : Nat} {G : Graph}

def Simple (n : Nat) (G : Graph) :=
  G.Nodup ∧ ∀ e ∈ G, e.1 < e.2 ∧ e.2 < n

def Adj (G : Graph) (x y : Nat) := (x,y) ∈ G ∨ (y,x) ∈ G

def NoP3 (G : Graph) :=
  ∀ x y z, x≠y → y≠z → x≠z → Adj G x y → Adj G y z → False

def NoIncreasingP3 (G : Graph) :=
  ∀ x y z, x<y → y<z → (x,y) ∈ G → (y,z) ∈ G → False

theorem few (s : Simple n G) (free : NoP3 G) : G.length ≤ n := by
  rw [← List.length_range (n:=n)]
  apply cardMap (f:=Prod.fst) s.1
  · exact fun e h => List.mem_range.mpr (Nat.lt_trans (s.2 e h).1 (s.2 e h).2)
  rintro ⟨x,y⟩ a ⟨z,w⟩ b eq
  change x=z at eq
  subst z
  by_cases e : y=w
  · exact Prod.ext rfl e
  exact False.elim (free y x w (Nat.ne_of_gt (s.2 _ a).1) (Nat.ne_of_lt (s.2 _ b).1)
    e (.inr a) (.inl b))

def bipartite (k : Nat) : Graph :=
  (square (List.range k)).map (fun e => (e.1,k+e.2))

theorem many (k : Nat) : Simple (2*k) (bipartite k) ∧
    NoIncreasingP3 (bipartite k) ∧ (bipartite k).length = k*k := by
  have sides : ∀ e ∈ bipartite k, e.1 < k ∧ k ≤ e.2 ∧ e.2 < 2*k := by
    intro e h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp h
    simp only [inSquare,List.mem_range] at m
    dsimp
    omega
  refine ⟨⟨mapDistinct (sqND List.nodup_range) ?_,?_⟩,?_,?_⟩
  · exact fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 (Nat.add_left_cancel (Prod.mk.inj h).2)
  · intro e h
    have := sides e h
    omega
  · intro x y z _ _ a b
    exact Nat.not_le_of_lt (sides _ b).1 (sides _ a).2.1
  simp only [bipartite,List.length_map,sqLength,List.length_range]

/-- Refutes the fixed-pattern exponent 1/3 under the printed domain.
C is the coefficient after cubing. -/
theorem obstruction (C N : Nat) :
    ∃ n, N ≤ n ∧ ∃ H, Simple n H ∧ NoIncreasingP3 H ∧
      ∀ G, Simple n G → NoP3 G → C*n*G.length^3 < H.length^3 := by
  let k := 16*C + N + 2
  have pos : 0 < k := by unfold k;omega
  obtain ⟨s,f,m⟩ := many k
  refine ⟨2*k,by unfold k;omega,bipartite k,s,f,?_⟩
  intro G a g
  have t := few a g
  rw [m]
  calc
    _ ≤ C*(2*k)*(2*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)
    _ = 16*C*k^4 := by
      rw [Nat.mul_pow,show (2:Nat)^3 = 8 by decide,show (16:Nat)=2*8 by decide,
        show k^4=k^3*k by rw [Nat.pow_succ]]
      ac_rfl
    _ < k^2*k^4 := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_lt_of_le (by unfold k;omega : 16*C<k) (Nat.le_self_pow (by decide) _))
      (Nat.pow_pos pos)
    _ = (k*k)^3 := by rw [← Nat.pow_add,Nat.mul_pow,← Nat.pow_add]
end Bridge.Clean.Strong.H30
