import AllFour.Stage
open Finset
namespace WA.Exec.Four
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ}
local notation "n" => Fintype.card V

structure Stage (V : Type) where
  pending : Finset (V × V)
  result : Accepted V
  rest : Finset (V × V)

def stages (N : Network V) : ℕ → Finset (V × V) → Tape V → List (Stage V)
  | 0, _, _ => []
  | k+1, P, C =>
    if P.card = 0 then [] else
      let a := phase N P (C.headD [])
      let T := remaining N P a.graph
      ⟨P,a,T⟩ :: stages N k T C.tail

def join : List (Stage V) → Ed V
  | [] => ∅
  | a::as => a.result.graph ∪ join as

/-- Exact stage trace, including residual demands and tape consumption. -/
inductive Legal (N : Network V) : Finset (V × V) → Tape V → List (Stage V) → Prop where
  | done {C} : Legal N ∅ C []
  | more {P C a T rest} (pos : 0 < #P)
      (chosen : phase N P (C.headD []) = a) (sub : a.graph ⊆ N.E)
      (res : T = leftOver N.real P a.graph (4*N.real.W)) (small : 128*#T ≤ #P)
      (later : Legal N T C.tail rest) : Legal N P C (⟨P,a,T⟩::rest)


def limit (m : ℕ) := Nat.log 2 (m*m)+1

theorem stages_spec (N : Network V) (C : Tape V) (k : ℕ) (fuel : #P < 2^k) :
    let s := stages N k P C
    Legal N P C s ∧ Spans N.real (join s) P (4*N.real.W) ∧
      #(join s) ≤ k*(403368*n*(fifth n)^2) ∧ s.length ≤ k := by
  induction k generalizing C P with
  | zero =>
    rw [pow_zero] at fuel
    have emp := card_eq_zero.mp (by omega : #P = 0)
    subst P
    exact ⟨.done,by simp [stages,join,Spans]⟩
  | succ k ih =>
    by_cases empty : #P = 0
    · obtain rfl := card_eq_zero.mp empty
      simp only [stages,card_empty,↓reduceIte]
      exact ⟨.done,by simp [join,Spans]⟩
    have pos := Nat.pos_of_ne_zero empty
    let A := phase N P (C.headD [])
    let T := remaining N P A.graph
    obtain ⟨sub,sz,red,_⟩ := phase_spec N pos C
    change 128*#T ≤ #P at red
    rw [pow_succ] at fuel
    obtain ⟨legal,sp,price,len⟩ := ih C.tail (P := T) (by omega)
    rw [stages,ite_eq_right empty]
    refine ⟨.more pos rfl sub (remain_eq sub) red legal,⟨union_subset sub sp.1,?_⟩,?_,Nat.succ_le_succ len⟩
    · intro p mem reach
      by_cases bad : p ∈ T
      · exact (sp.2 p bad reach).mono subset_union_right
      have ok : OK N.real A.graph (4*N.real.W) p :=
        Classical.byContradiction (fun no => bad ((remain_iff sub).mpr ⟨mem,no⟩))
      exact (ok reach).mono subset_union_left
    apply (card_union_le ..).trans
    exact (Nat.add_le_add sz price).trans (by rw [Nat.succ_mul k,add_comm])

theorem solve_spec (N : Network V) (C : Tape V) :
    let s := stages N (limit n) univ C
    Legal N univ C s ∧ Spans N.real (join s) univ (4*N.real.W) ∧
      Independent.Preserves N.real (join s) univ (4*N.real.W) ∧
      #(join s)^5 ≤ (1613472*limit n)^5*n^7 ∧ s.length ≤ limit n := by
  have fuel : #(univ : Finset (V × V)) < 2^limit n := by
    simpa [limit] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n*n)
  obtain ⟨legal,sp,sz,len⟩ := stages_spec N C _ fuel
  refine ⟨legal,sp,Independent.equivalent.mp sp,(Nat.pow_le_pow_left sz 5).trans ?_,len⟩
  rw [mul_pow,mul_pow (403368*n),show ((fifth n)^2)^5 = ((fifth n)^5)^2 by ring]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fifth_bounds n).2 2))).trans
  apply le_of_eq
  ring

end WA.Exec.Four
