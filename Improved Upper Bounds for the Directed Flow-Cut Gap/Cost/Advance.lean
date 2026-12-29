import Cost.Slack
namespace Directed.Serial
open Finset Difference
variable {N : Type} [Fintype N] [LinearOrder N] {K W : ℕ}
    {A : N → N → Word} {c : N → N → ℚ} {d : N → ℚ}

def advance (D : Arcs N) (a b : N) : ℕ → (N → N → Word) → (N → N → Word) × ℕ × ℕ
 | 0,u => (u,0,0)
 | k+1,u =>
   let m := mask u
   let S := seen m.1 D a
   if b ∈ S then (u,m.2,Fintype.card N) else
     let p := refresh u S
     let q := advance D a b k p.1
     (q.1,m.2+p.2+q.2.1,Fintype.card N+q.2.2)

def stride (r W : ℕ) := r^2*(16*W)

theorem advance_spec (hk : 0 < K) (s : Stored K W c d A) (e : Space K W c)
    (fit : Fits c d) {D : Arcs N} (h : Tight c d D) (a b : N) (k : ℕ) :
    let u := advance D a b k A
    Stored K W c (grow c D a b k d) u.1 ∧ u.2.1 ≤ k*stride (Fintype.card N) W ∧
      u.2.2 = stages c D a b k d := by
  induction k generalizing d A with
  | zero => simp [advance,grow,stages,s]
  | succ k ih =>
    obtain ⟨x,y⟩ := mask_spec s hk
    simp only [advance,x,seen_eq,grow,stages,Nat.succ_mul k,add_comm (k*stride _ _)]
    by_cases stop : b ∈ reach c d D a
    · simp only [stop,↓reduceIte,add_zero,and_true]
      refine ⟨s,y.trans ((Nat.mul_le_mul_left _ ?_).trans (Nat.le_add_right ..))⟩
      omega
    simp only [stop,↓reduceIte]
    obtain ⟨u,v,_⟩ := shifted fit h stop
    obtain ⟨w,g⟩ := refresh_spec s e u (reached.mpr (.refl a)) stop
    obtain ⟨a1,a2,a3⟩ := ih w u v
    refine ⟨a1,Nat.add_le_add ((Nat.add_le_add y g).trans_eq ?_) a2,by rw [a3]⟩
    unfold stride; ring
end Directed.Serial
