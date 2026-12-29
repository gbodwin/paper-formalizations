import Additive.Gap

/-! Explicit geodesic certificates for the two stages before subdivision. -/
namespace AdditiveLB
open SimpleGraph Base

variable {V P W : Type} {k : ℕ}

structure Route (G : SimpleGraph W) (f : W → ℕ) (c : ℕ) (w : ℕ → W) (n : ℕ) : Prop where
  pos : 0 < c
  step : ∀ i, i < n → G.Adj (w i) (w (i+1))
  rise : ∀ i, i ≤ n → f (w i) = i*c
  bound : ∀ x y, G.Adj x y → f y ≤ f x + c
  only : ∀ i, i < n → ∀ y, G.Adj (w i) y → f (w i) + c ≤ f y → y = w (i+1)

namespace Route
variable {G : SimpleGraph W} {f : W → ℕ} {c : ℕ} {w : ℕ → W} {n : ℕ}
    (R : Route G f c w n)
include R

theorem unique (p : G.Walk (w 0) (w n)) (short : p.length ≤ n) :
    p.length = n ∧ ∀ i ≤ n, p.getVert i = w i := by
  have h0 := R.rise 0 (Nat.zero_le n)
  have hn := R.rise n le_rfl
  have up (i : ℕ) (hi : i ≤ p.length) : f (p.getVert i) ≤ i*c := by
    induction i with
    | zero => rw [p.getVert_zero,h0]
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (R.bound _ _ (p.adj_getVert_succ hi)).trans (Nat.add_le_add_right (ih (by omega)) _)
  have u := up p.length le_rfl
  rw [p.getVert_length,hn,Nat.mul_le_mul_right_iff R.pos] at u
  have len := le_antisymm short u
  have down (i : ℕ) (hi : i ≤ n) : i*c ≤ f (p.getVert i) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have eq := p.getVert_length
      rw [len] at eq
      rw [eq,hn]
    | of_succ i lt ih =>
      have e := R.bound _ _ (p.adj_getVert_succ (show i < p.length by omega))
      rw [Nat.succ_mul] at ih
      omega
  refine ⟨len, fun i hi ↦ ?_⟩
  induction i with
  | zero => exact p.getVert_zero
  | succ i ih =>
    apply R.only i hi
    · rw [← ih (by omega)]
      exact p.adj_getVert_succ (by omega)
    · rw [R.rise _ (by omega),← Nat.succ_mul]
      exact down _ hi

theorem length_eq : G.edist (w 0) (w n) = ↑n := by
  have can (i : ℕ) (hi : i ≤ n) : G.edist (w 0) (w i) ≤ ↑i := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply concat (ih (by omega))
      rw [edist_eq_one_iff_adj.mpr (R.step i hi), Nat.cast_one]
  refine le_antisymm (can n le_rfl) ?_
  apply le_iInf
  intro p
  apply ENat.natCast_le_natCast.mpr
  by_contra! lt
  exact lt.ne (R.unique p lt.le).1
end Route

variable (B : Base V P k)
def raw : SimpleGraph V where
  Adj x y := ∃ p i, i < k ∧
    ((x = B.pos p i ∧ y = B.pos p (i+1)) ∨ (y = B.pos p i ∧ x = B.pos p (i+1)))
  symm := ⟨by rintro _ _ ⟨p,i,h,e⟩; exact ⟨p,i,h,e.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨p,i,h,e⟩
    have t := congrArg (B.rank p) (show B.pos p i = B.pos p (i+1) by
      rcases e with ⟨rfl,u⟩|⟨rfl,u⟩ <;> exact u)
    rw [B.rank_eq _ _ h.le,B.rank_eq _ _ h] at t
    omega⟩

theorem delta (p q : P) (i : ℕ) (hi : i < k) :
    B.level p (B.pos q (i+1)) ≤ B.level p (B.pos q i) + (radius k+2) ∧
    (B.level p (B.pos q i) + (radius k+2) ≤ B.level p (B.pos q (i+1)) → q = p) := by
  by_cases e : q = p
  · subst q
    have hk : 0 < k := by omega
    rw [B.level_pos _ _ hi hk,B.level_pos _ _ hi.le hk,Nat.mul_succ]
    exact ⟨le_rfl,fun _ ↦ rfl⟩
  have := B.forward p q i hi e
  exact ⟨by omega,fun _ ↦ by omega⟩

theorem base_route (p : P) (hk : 0 < k) :
    Route (raw B) (B.level p) (radius k+2) (B.pos p) k where
  pos := by omega
  step i hi := ⟨p,i,hi,Or.inl ⟨rfl,rfl⟩⟩
  rise i hi := (B.level_pos p i hi hk).trans (Nat.mul_comm _ _)
  bound := by
    rintro _ _ ⟨q,i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (delta B p q i hi).1
    · have := B.reverse p q i hi
      omega
  only := by
    rintro i hi y ⟨q,j,hj,⟨e,rfl⟩|⟨rfl,e⟩⟩ l
    · rw [e] at l
      obtain rfl := (delta B p q j hj).2 l
      have t := congrArg (B.rank q) e
      rw [B.rank_eq _ _ hi.le,B.rank_eq _ _ hj.le] at t
      rw [t]
    · rw [e] at l
      have := B.reverse p q j hj
      omega

theorem edge_owner (p q : P) (i j : ℕ) (hi : i < k) (hj : j < k)
    (e : s(B.pos p i,B.pos p (i+1)) = s(B.pos q j,B.pos q (j+1))) : q = p := by
  have l := ((base_route B p (by omega)).rise i hi.le)
  have t := ((base_route B p (by omega)).rise (i+1) hi)
  rw [Nat.succ_mul] at t
  rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,v⟩ <;> rw [u] at l <;> rw [v] at t
  · exact (delta B p q j hj).2 (by omega)
  · have := B.reverse p q j hj
    omega

end AdditiveLB
