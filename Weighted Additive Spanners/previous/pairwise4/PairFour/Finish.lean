import PairFour.Stage
open Finset
namespace WA.Exec.Demand
open Four (remaining remain_iff remain_eq)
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

theorem shrink {p t : ℕ} (pos : 0 < p) (h : 128*t ≤ p) :
    3*(seventh t)^2 ≤ 2*(seventh p)^2 := by
  let d := seventh p
  let u := if d = 1 then 0 else (d+1)/2
  have hd : 0 < d := seventh_pos pos
  have le : 3*u ≤ 2*d := by unfold u; split <;> omega
  have hp : p ≤ d^7 := (seventh_bounds p).1
  have sz : t ≤ u^7 := by
    by_cases he : d = 1
    · rw [he,one_pow] at hp; omega
    have dl : d ≤ 2*u := by simp [u,he]; omega
    have sm := hp.trans (Nat.pow_le_pow_left dl 7)
    rw [mul_pow] at sm
    omega
  have bound := (Nat.mul_le_mul_left 3 ((seventh_min ..).mpr sz)).trans le
  have sq := Nat.pow_le_pow_left bound 2
  rw [mul_pow,mul_pow] at sq
  change 3*(seventh t)^2 ≤ 2*d^2
  omega

omit [LinearOrder V] [Fintype V] in
theorem coeff_tail (C : Tape V) : coeff C.tail ≤ coeff C := by
  cases C with
  | nil => exact le_rfl
  | cons a t => cases t <;> norm_num [coeff]

theorem stages_spec (N : Network V) (C : Tape V) (k : ℕ) (fuel : #P ≤ k) :
    let s := stages N k P C
    Legal N P C s ∧ Spans N.real (join s) P (4*N.real.W) ∧
      #(join s) ≤ 3*(coeff C*n)*(seventh #P)^2 := by
  induction k generalizing C P with
  | zero =>
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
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
    obtain ⟨legal,sp,price⟩ := ih C.tail (P := T) (by omega)
    rw [stages,ite_eq_right empty]
    refine ⟨.more pos rfl sub (remain_eq sub) red legal,⟨union_subset sub sp.1,?_⟩,?_⟩
    · intro p mem reach
      by_cases bad : p ∈ T
      · exact (sp.2 p bad reach).mono subset_union_right
      have ok : OK N.real A.graph (4*N.real.W) p :=
        Classical.byContradiction (fun no => bad ((remain_iff sub).mpr ⟨mem,no⟩))
      exact (ok reach).mono subset_union_left
    have recost : #(join (stages N k T C.tail)) ≤ 2*(coeff C*n)*(seventh #P)^2 := by
      apply price.trans
      rw [mul_comm 3 (coeff C.tail*n),mul_comm 2 (coeff C*n),mul_assoc _ 3,mul_assoc _ 2]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (coeff_tail C)) (shrink pos red)
    apply (card_union_le ..).trans
    exact (Nat.add_le_add sz recost).trans (by apply le_of_eq; ring)

theorem solve_spec (N : Network V) (P : Finset (V × V)) (C : Tape V) :
    let s := stages N #P P C
    Legal N P C s ∧ Spans N.real (join s) P (4*N.real.W) ∧
      Independent.Preserves N.real (join s) P (4*N.real.W) ∧
      #(join s)^7 ≤ (12*coeff C*n)^7*#P^2 := by
  obtain ⟨legal,sp,sz⟩ := stages_spec N C #P (P := P) le_rfl
  refine ⟨legal,sp,Independent.equivalent.mp sp,(Nat.pow_le_pow_left sz _).trans ?_⟩
  rw [mul_pow]
  rw [← pow_mul, Nat.mul_comm 2 7, pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (seventh_bounds #P).2 2)).trans
    (by apply le_of_eq; ring)

end WA.Exec.Demand
