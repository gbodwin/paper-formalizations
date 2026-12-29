import Additive.Product
namespace AdditiveLB
open SimpleGraph Base
variable {V P : Type} {k : ℕ} (B : Base V P k)
variable (r : P × P) (M : Set (P × P))

def X (i : Fin k) : Arc V P k := (false,r.1,i,B.pos r.2 i)
def Y (i : Fin k) : Arc V P k := (true,r.2,i,B.pos r.1 (i.val+1))

def src (hk : 0 < k) := left (X B r ⟨0,hk⟩)
def tgt (hk : 0 < k) := right (Y B r ⟨k-1,by omega⟩)
def cost (k : ℕ) := 2*k*(radius k + 1) - 1

theorem concat {W : Type} {G : SimpleGraph W} {x y z : W} {a b : ℕ}
    (p : G.edist x y ≤ a) (q : G.edist y z ≤ b) : G.edist x z ≤ ↑(a+b : ℕ) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add p q)

theorem short_link {x y : Node V P k} (h : Link B M x y) :
    (graph B M).edist x y ≤ ↑(1 : ℕ) := by
  rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
  by_cases e : x = y
  · exact Or.inr e
  exact Or.inl ⟨e,Or.inl h⟩

theorem segment (a : Arc V P k) :
    (graph B M).edist (left a) (right a) ≤ ↑(radius k) := by
  suffices t : ∀ i (hi : i ≤ radius k),
      (graph B M).edist (left a) (a,⟨i,Nat.lt_succ_of_le hi⟩) ≤ ↑i from t _ le_rfl
  intro i hi
  induction i with
  | zero => simp [left]
  | succ i ih =>
    exact concat (ih (by omega)) (short_link B M (.step _ _ rfl rfl))

theorem cheap (hk : 0 < k) (on : r ∈ M) :
    (graph B M).edist (src B r hk) (tgt B r hk) ≤ ↑(cost k) := by
  have path (i : ℕ) (hi : i < k) :
      (graph B M).edist (src B r hk) (right (Y B r ⟨i,hi⟩)) ≤
        ↑(2*i*(radius k+1) + radius k + 1 + radius k) := by
    have pre : (graph B M).edist (src B r hk) (right (X B r ⟨i,hi⟩)) ≤
        ↑(2*i*(radius k+1) + radius k) := by
      induction i with
      | zero =>
        rw [mul_zero,zero_mul,zero_add]
        exact segment B M _
      | succ i ih =>
        have turn1 := short_link B M (Link.turn (X B r ⟨i,by omega⟩)
          (Y B r ⟨i,by omega⟩) rfl on)
        have turn2 := short_link B M (Link.turn (Y B r ⟨i,by omega⟩)
          (X B r ⟨i+1,hi⟩) rfl on)
        have h := concat (concat (concat (concat (ih (by omega)) turn1)
          (segment B M _)) turn2) (segment B M _)
        convert h using 2
        ring
    exact concat (concat pre (short_link B M (Link.turn _ (Y B r ⟨i,hi⟩) rfl on)))
      (segment B M _)
  have h := path (k-1) (by omega)
  have e : 2*(k-1)*(radius k+1) + radius k + 1 + radius k = cost k := by
    unfold cost
    have g : 2*k*(radius k+1) = 2*(k-1)*(radius k+1) + 2*(radius k+1) := by
      conv => lhs; arg 1; arg 2; rw [show k = k-1+1 by omega]
      ring
    omega
  rw [e] at h
  exact h

theorem expensive (hk : 0 < k) (off : r ∉ M) :
    ↑(cost k + (2*k-1)) ≤ (graph B M).edist (src B r hk) (tgt B r hk) := by
  apply lipschitz (potential B r)
  · intro x y h
    rcases h.2 with e|e
    · exact (unit B r M off e).1
    · exact (unit B r M off e).2
  unfold src tgt
  rw [atLeft,atRight]
  simp only [low,high,hit,fixed,origin,dest,X,Y,Bool.false_eq_true,↓reduceIte,
    show k-1+1 = k by omega, B.level_pos _ 0 (Nat.zero_le k) hk,
    B.level_pos _ k le_rfl hk]
  unfold cost
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_zero, Nat.mul_comm (radius k) k, Nat.mul_assoc 2 k]
  omega

end AdditiveLB
