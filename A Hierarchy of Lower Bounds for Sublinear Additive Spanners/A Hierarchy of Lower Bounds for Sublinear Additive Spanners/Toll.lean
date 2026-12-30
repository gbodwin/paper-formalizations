import Lanes
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {T W : ℕ}
def bonus (s : S T) (j : J T) (u : A T) (v : Fin T) (r : S T) (k : J T) (t : ℕ) :=
  if r = s then
    if k.1 = j.1 ∧ u.val < t then
      if k = j ∧ P T + v.val < t then 4 else 2
    else 0
  else if r.2 = s.2 ∧ k = j then 4 else 2

def price (s : S T) (j : J T) (u : A T) (v : Fin T) : V T W → ℕ :=
  paint (fun r k t => t+1+bonus s j u v r k t)
    (fun r => if r = s then 0 else 4)
    (fun i k => L T+2+(if i = s.2 ∧ k = j then 4 else 0))
    (fun g h => Sum.elim
      (fun t => t.val+1+(if g = s.1 then 1 else 3))
      (fun k => P T+k.2.val+2+(if g = s.1 ∧ k.1 ≠ j.1 then 1 else 3)) h)

def paid (E : Edges (V T W)) (s : S T) (j : J T) (t : ℕ) :=
  arc E (node s j t) (node s j (t+1))

theorem stable (E : Edges (V T W)) (s : S T) (j : J T) (u : A T) (v : Fin T)
    (first : ∀ b, ¬paid E s (j.1,b) u.val)
    (last : ¬paid E s j (P T+v.val))
    (r : S T) (k : J T) (t : ℕ) (h : paid E r k t) :
    bonus s j u v r k (t+1) = bonus s j u v r k t := by
  unfold bonus
  by_cases hr : r = s
  · subst r
    have h1 : (k.1 = j.1 ∧ u.val < t+1) ↔ (k.1 = j.1 ∧ u.val < t) := by
      by_cases e : k.1 = j.1
      · have ne : t ≠ u.val := by
          intro ht
          apply first k.2
          simpa only [← e,← ht] using h
        simp only [e,true_and];omega
      simp [e]
    have h2 : (k = j ∧ P T+v.val < t+1) ↔ (k = j ∧ P T+v.val < t) := by
      by_cases e : k = j
      · subst k
        have : t ≠ P T+v.val := fun g => last (g ▸ h)
        simp;omega
      simp [e]
    simp only [h1,h2]
  simp [hr]

theorem price_link (E : Edges (V T W)) (s : S T) (j : J T) (u : A T) (v : Fin T)
    (first : ∀ b, ¬paid E s (j.1,b) u.val)
    (last : ¬paid E s j (P T+v.val))
    {x y : V T W} (e : Link x y)
    (buy : ∀ r k t, t < L T → x = node r k t → y = node r k (t+1) → paid E r k t) :
    Close (price s j u v x) (price s j u v y) := by
  unfold price Close
  cases e with
  | up r k t ht =>
    rw [onNode ht.le,onNode ht,stable E s j u v first last r k t (buy _ _ _ ht rfl rfl)]
    omega
  | start r k w =>
    rw [onNode (Nat.zero_le _)]
    simp only [leaf,left,paint,bonus,Nat.not_lt_zero,and_false,ite_false]
    split_ifs <;> omega
  | stop r k w =>
    rw [onNode le_rfl]
    have hu : u.val < L T := by unfold L;omega
    have hv : P T+v.val < L T := by unfold L;omega
    simp only [leaf,right,paint,bonus,hu,hv,and_true]
    by_cases hr : r = s
    · subst r
      by_cases hk : k = j
      · subst k; simp
      simp only [hk,and_false,ite_false,ite_true]
      split_ifs <;> omega
    simp only [ite_eq_right hr]
    split_ifs <;> omega
  | early r k t w =>
    have h : t.val ≤ L T := by unfold L;omega
    rw [onNode h]
    simp only [leaf,hub,paint,Sum.elim_inl,bonus]
    by_cases hr : r = s
    · subst r
      simp only [ite_true,show ¬ P T+v.val < t.val by omega,and_false,ite_false]
      split_ifs <;> omega
    have h2 : r.1 = s.1 → r.2 ≠ s.2 := fun a b => hr (Prod.ext a b)
    simp only [ite_eq_right hr]
    by_cases hg : r.1 = s.1
    · simp [hg,h2 hg]
    simp only [ite_eq_right hg]
    split_ifs <;> omega
  | late r k t w =>
    have h : P T+t.val+1 ≤ L T := by unfold L;omega
    rw [onNode h]
    simp only [leaf,hub,paint,Sum.elim_inr,bonus,show u.val < P T+t.val+1 by omega,and_true]
    by_cases hr : r = s
    · subst r
      by_cases hk : k.1 = j.1
      · simp only [hk,ne_eq,not_true_eq_false,and_false,ite_false,ite_true]
        split_ifs <;> omega
      simp [hk]
    have h2 : r.1 = s.1 → r.2 ≠ s.2 := fun a b => hr (Prod.ext a b)
    simp only [ite_eq_right hr]
    by_cases hg : r.1 = s.1
    · simp only [hg,h2 hg,false_and,ite_false]
      split_ifs <;> omega
    simp only [hg,false_and,ite_false]
    split_ifs <;> omega
end Lanes
end
