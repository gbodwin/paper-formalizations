import SubsetFT.Asymptotic
namespace SubsetFT.Boundary
open Rect Attach

/-- The two-edge bypass 0→2→3 has no single connector between surviving
original shortest paths. The arc 2→1 is the return arc through the failure. -/
inductive arc : Rel 4 where
  | sx : arc 0 1
  | xt : arc 1 3
  | xy : arc 1 2
  | yx : arc 2 1
  | sy : arc 0 2
  | yt : arc 2 3

def cost : Cost 4 Nat := fun i j =>
  if i = 0 ∧ j = 2 then 3 else if i = 2 ∧ j = 3 then 5 else 1

def failed := cut arc (.vertex 1)
def potential (i : Fin 4) := if i = 0 then 0 else if i = 1 then 1 else 2
def alt (i : Fin 4) := if i = 0 then 0 else if i = 2 then 3 else 8

theorem lower {s t d} {H : Rel 4} (f : Fin 4 → Nat)
    (feasible : ∀ i j, H i j → f j ≤ f i + cost i j)
    (p : Walk H cost s t d) : f t ≤ f s + d := by
  induction p with
  | nil => omega
  | step _ h ih => have := feasible _ _ h; omega

theorem valid (i j : Fin 4) (e : failed i j) :
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) := by
  obtain ⟨h,k⟩ := e
  cases h <;> simp [live] at *

theorem bypass {s t d} (p : Walk failed cost s t d) : alt t ≤ alt s + d := by
  apply lower _ _ p
  intro i j e
  rcases valid _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem connector_fails :
    Positive arc cost ∧ arc 1 2 ∧ arc 2 1 ∧
    Best arc cost 0 3 2 ∧ Best failed cost 0 3 8 ∧
    ¬∃ u v a b, failed u v ∧ Best arc cost 0 u a ∧ Walk failed cost 0 u a ∧
      Best arc cost v 3 b ∧ Walk failed cost v 3 b := by
  have sy : failed 0 2 := ⟨arc.sy,by simp [live]⟩
  have yt : failed 2 3 := ⟨arc.yt,by simp [live]⟩
  refine ⟨?_,arc.xy,arc.yx,⟨.step (.step .nil arc.sx) arc.xt,?_⟩,
    ⟨.step (.step .nil sy) yt,?_⟩,?_⟩
  · intro i j e
    cases e <;> decide
  · intro d p
    have h := lower potential (by intro i j e;cases e <;> decide) p
    simpa [potential] using h
  · intro d p
    simpa [alt] using bypass p
  rintro ⟨u,v,a,b,e,l,q,r,g⟩
  rcases valid _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have small : b ≤ 2 := r.2 (.step (.step .nil arc.yx) arc.xt)
    have large : 8 ≤ 3+b := bypass g
    omega
  have small : a ≤ 2 := l.2 (.step (.step .nil arc.sx) arc.xy)
  have large : 3 ≤ 0+a := bypass q
  omega

def Linear32 :=
  ∃ K b : Nat, ∀ n, b ≤ n → ∀ (G : Rel n) (s t : Fin n),
    ∃ H, Preserves G H (unit n) (onePair s t) (single true true) ∧ AtMost true H (K*n)

/-- Internal incompatibility of the literal unqualified 32 and Hypothesis 8.
No external lower bound is used here. -/
theorem not_linear {C D n₀} (h : Hyp8 C D n₀) : ¬Linear32 := by
  rintro ⟨K,b,lin⟩
  let M := (2*(1+21*C))^4*D
  let N := (1+21*C)*(n₀+1)+b+M*K^3+1
  obtain ⟨G,s,t,k⟩ := theorem39 h N (by unfold N;omega)
  obtain ⟨H,pr,E,cov,size⟩ := lin N (by unfold N;omega) G s t
  have le : N^4 ≤ M*(K*N)^3 :=
    Nat.le_trans (k H pr E cov) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
  rw [Nat.mul_pow,← Nat.mul_assoc,Nat.pow_succ N 3,Nat.mul_comm (N^3)] at le
  have pn : 0 < N := by unfold N;omega
  have := Nat.le_of_mul_le_mul_right le (Nat.pow_pos pn)
  unfold N at *
  omega
end SubsetFT.Boundary
