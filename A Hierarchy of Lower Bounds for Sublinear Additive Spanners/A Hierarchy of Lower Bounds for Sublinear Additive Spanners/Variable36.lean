import Full31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Adaptive36
variable {V : Type} {G S : Graph V} {K R i I p : ℕ}

/-- Common portion of the two already constructed hierarchies. -/
structure Frame (G S : Graph V) (K : ℕ) where
  centers : ℕ → Set V
  sub : ∀ x y, S.adj x y → G.adj x y
  base : Local G S (centers 1) 1 0 1
  forest : ∀ i, 1 ≤ i → i ≤ K+1 → Forest G S (centers i)
  bridge : ∀ i, i < K → Join G S (centers (i+1)) (centers (i+2))
    (4^(i+1)+2*incl 4 1 i) (extra 1 (i+1)) (margin 2 (i+1))
  top : centers (K+1) = ∅

def capped (T : Cap G S K R 1 2) : Frame G S K :=
  ⟨T.centers,T.sub,T.base,T.forest,fun i hi u hu v hv m h =>
    T.bridge _ (by omega) hi u hu v hv m
      (h.trans (capBound T.lower T.lower (by decide) rfl i)),T.top⟩

def ordinary (T : Layers G S K R 1 2) (hr : 4 ≤ R) : Frame G S K :=
  ⟨T.centers,T.sub,T.base,T.forest,fun i hi u hu v hv m h =>
    T.bridge _ (by omega) hi u hu v hv m
      (h.trans ((cutoff (by decide : 2 ≤ 4) (by decide : 0 < 1) 2 i).trans
        (Nat.pow_le_pow_left (by omega) _))),T.top⟩

/-- p is a path length. I bounds access on an incomplete path.
The last invariant limits the price of choosing a larger block. -/
structure State (K i p I : ℕ) : Prop where
  pos : 0 < p
  small : p ≤ 4^i
  access : I ≤ incl 4 1 i
  reserve : 4*I+2 ≤ K*p
  price : K*p ≤ K*2^i + 16*I

theorem select (hk : 32 ≤ K) (st : State K i p I) :
    ∃ l : ℕ, (l = 2 ∨ l = 4) ∧
      State K (i+1) (l*p) (l*p+3*I+margin 2 (i+1)) := by
  obtain ⟨a,b,c,d,e⟩ := st
  have m : margin 2 (i+1) ≤ 2 := by unfold margin; split <;> omega
  have kp := Nat.mul_le_mul_right p hk
  have f : 32 ≤ K*p := hk.trans (Nat.le_mul_of_pos_right _ a)
  unfold incl at *
  simp only [Nat.mul_one] at c
  by_cases h : 4*(2*p+3*I+margin 2 (i+1))+2 ≤ 2*(K*p)
  · refine ⟨2,Or.inl rfl,?_⟩
    constructor
    all_goals try omega
    all_goals simp only [incl,incomplete, Nat.mul_one,pow_succ,Nat.mul_left_comm K 2 p,
      ← Nat.mul_assoc K (2^i) 2]; omega
  · refine ⟨4,Or.inr rfl,?_⟩
    constructor
    all_goals try omega
    all_goals simp only [incl,incomplete, Nat.mul_one,pow_succ,Nat.mul_left_comm K 4 p]; omega

theorem extend (T : Frame G S K) (hi : i < K) (st : State K i p I)
    (loc : Local G S (T.centers (i+1)) p (K*p) I)
    {l : ℕ} (hl : l = 2 ∨ l = 4) :
    Local G S (T.centers (i+2)) (l*p) (K*(l*p)) (l*p+3*I+margin 2 (i+1)) := by
  intro x y n w hn
  have bound : n+2*I ≤ 4^(i+1)+2*incl 4 1 i := by
    rw [pow_succ']
    exact Nat.add_le_add (hn.trans (Nat.mul_le_mul (by omega) st.small))
      (Nat.mul_le_mul_left _ st.access)
  rw [Nat.mul_left_comm K]
  rcases intervals loc l w hn with h|h
  · exact Or.inl h
  rcases resolve T.sub (T.forest _ (by omega) (by omega)) (T.bridge i hi) h bound with g|⟨u,v⟩
  · have ex : extra 1 (i+1) ≤ 2 := by unfold extra;split <;> decide
    have r := st.reserve
    exact Or.inl (g.weaken (by rcases hl with rfl|rfl <;> norm_num <;> omega))
  exact Or.inr ⟨u.more (by omega),v.more (by omega)⟩

end Adaptive36
