import Cost.Least
namespace Directed.Serial
open Finset Difference
variable {N : Type} [Fintype N] [LinearOrder N] {K W : ℕ}
    {A : N → N → Word} {c : N → N → ℚ} {d : N → ℚ}

def Space (K W : ℕ) (c : N → N → ℚ) := ∀ i j, (c i j+c j i)*K < (2:ℚ)^W

omit [Fintype N] [LinearOrder N] in
theorem room (e : Space K W c) (f : Fits c d) (i j) :
    0 ≤ slack c d i j * K ∧ slack c d i j * K < (2:ℚ)^W :=
  ⟨mul_nonneg (sub_nonneg.mpr (f i j)) (by positivity),
   lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by unfold slack; linarith [f j i]) (by positivity))
    (e i j)⟩

def update (S : Finset N) (q : Word) (i j : N) (x : Word) :=
  if i ∈ S then
    if j ∈ S then (x,0) else let u := subtract x q false; (u.1,u.2.2)
  else if j ∈ S then add x q false else (x,0)

omit [Fintype N] in
theorem update_fee (S : Finset N) (q : Word) (i j : N) (x : Word) (ex : x.length = W)
    (eq : q.length = W) : (update S q i j x).2 ≤ 7*W := by
  have h := ex.trans eq.symm
  have sub := (cmp_spec h).2.2.2
  have fee (a b : Word) (c : Bool) (e : a.length = b.length) : (add a b c).2 = 5*a.length := by
    induction a generalizing b c with
    | nil => cases b <;> simp [add]
    | cons a l ih =>
      cases b with
      | nil => simp at e
      | cons y t =>
        have z := ih t (cell a y c).2 (by simpa using e)
        simp only [add,List.length_cons,z]; omega
  have := fee _ _ false h
  unfold update; split <;> split <;> try simp only
  all_goals omega

theorem updated (e : Space K W c) (s : Stored K W c d A) {S : Finset N}
    (f : Fits c (shift c d S)) (q : Word) (len : q.length = W)
    (v : (value q:ℚ) = delta c d S*K) :
    Stored K W c (shift c d S) (fun i j => (update S q i j (A i j)).1) := by
  intro i j
  obtain ⟨l,z⟩ := s i j
  have eq := l.trans len.symm
  have h := room e f i j
  simp only [update,slack,shift,Program.cache_eq] at h ⊢
  unfold slack at z
  by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp only [a,b,↓reduceIte] at h ⊢
  · exact ⟨l,z⟩
  · obtain ⟨r,_,u,_⟩ := cmp_spec eq
    have g : value q ≤ value (A i j) := by
      apply (Nat.cast_le (α:=ℚ)).mp; rw [z,v]; linarith [h.1]
    have m := congrArg (fun t : ℕ => (t:ℚ)) (u g)
    simp only [Nat.cast_add,z,v] at m
    exact ⟨r.trans l,by linarith⟩
  · have small : value (A i j) + value q + bit false < 2^(A i j).length := by
      apply (Nat.cast_lt (α:=ℚ)).mp
      simp only [bit,Bool.false_eq_true,↓reduceIte,add_zero,Nat.cast_add,Nat.cast_pow,
        Nat.cast_ofNat,z,v,l]
      linarith [h.2]
    obtain ⟨r,m,_⟩ := add_spec _ _ false eq small
    refine ⟨r.trans l,?_⟩
    rw [m]
    simp [bit,z,v]
    ring
  exact ⟨l,by rw [z]; ring⟩
end Directed.Serial
