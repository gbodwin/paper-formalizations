import DynamicSpanners.Buffered.Copies
import RegroupService
namespace DynamicSpanners.Regroup
open Finset Buffered
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Six membership changes at the parent, at most twelve residual arc edits
and six membership changes for each of those at the child. One additional
slot per arc toggle updates the directed bucket even if the opposite arc
survives. Pad with no-ops. -/
def clock (i : ℕ) := (7 + 12*7)*i

def Result (E : ℕ → V × V) (G : Graph V) (F J : Book V)
    (x a h M B P t : ℕ) (us : List (List V)) : Prop :=
  let d := a*h^2
  let xs := select E d x B t us
  let H := answer G F J (seed x xs d) d
  xs ∈ us ∧ Spanner 5 G H ∧ H.card ≤ 25*M^2*h^2 ∧
  ∀ (jobs : ℕ → List ℕ),
    (∀ i < t, (jobs i).length ≤ charge (draws (Fintype.card V) x d) (a*d) (E i) xs) →
    through (serve jobs P) t = through jobs t

theorem select_mem (E : ℕ → V × V) (d x B : ℕ) {F : Book V} {t : ℕ} {us : List (List V)}
    (yes : Success E d x B F t us) : select E d x B t us ∈ us := by
  induction us with
  | nil => simp [Success] at yes
  | cons y ys ih =>
    by_cases ok : debt E (draws (Fintype.card V) x d) B y t = 0
    · simp [select,ok]
    · have h : Success E d x B F t ys := by
        refine ⟨?_,fun z m => yes.2 z (List.mem_cons_of_mem _ m)⟩
        obtain ⟨z,m,w⟩ := yes.1
        rcases List.mem_cons.mp m with rfl | a
        · exact False.elim (ok w)
        · exact ⟨z,a,w⟩
      simpa [select,ok] using
        List.mem_cons_of_mem y (ih h)

theorem at_time (E : ℕ → V × V) {G : Graph V} {F J : Book V}
    {x a h M b P t r N : ℕ} (s : Scale (Fintype.card V) x a h M)
    (f : Fits (a*(a*h^2)) G F) (j : Fits (a*(a*h^2)) (residual (a*h^2) F) J)
    (fit : a*(a*h^2)*reserve b M h ≤ Fintype.card V*P) (len : t < 2^b)
    (pos : 0 < reserve b M h) (amp : 2*N ≤ 2^r) (hit : 2*N*(r*(10*M^2)) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    N * (bad U (Result E G F J x a h M (reserve b M h) P t)).card ≤ U.card := by
  intro U
  let d := a*h^2
  let B := reserve b M h
  have price : 2*(b*(4*draws (Fintype.card V) x d)) ≤ B := by
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left b
      (Nat.mul_le_mul_left 4 (palette s)))).trans (le_of_eq (by unfold B reserve; ring))
  obtain ⟨one,two,_⟩ := counts s f j
  have c : (F ∪ J).card ≤ 10*M^2 := by have := card_union_le F J; omega
  have z := reliability E d x B (F ∪ J) t b r 2 N len pos price amp
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)).trans hit)
  apply le_trans _ z
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro us m
  obtain ⟨e,no⟩ := mem_bad_iff.mp m
  refine mem_bad_iff.mpr ⟨e,fun yes => no ?_⟩
  obtain ⟨ready,good⟩ := selected E d x B yes
  obtain ⟨span,sz⟩ := compiled s f j _ good
  exact ⟨select_mem E d x B yes,span,sz,fun jobs limit =>
    finished E _ _ _ _ _ jobs t limit fit ready⟩

/-- Simultaneous guarantee on a finite oblivious sequence of block layouts.
The schedule and the slot changes in E must be fixed before drawing tapes. -/
theorem grouped (E : ℕ → V × V) (G : ℕ → Graph V) (F J : ℕ → Book V)
    {x a h M b P r T c : ℕ} (s : Scale (Fintype.card V) x a h M)
    (f : ∀ i < T, Fits (a*(a*h^2)) (G i) (F i))
    (j : ∀ i < T, Fits (a*(a*h^2)) (residual (a*h^2) (F i)) (J i))
    (fit : a*(a*h^2)*reserve b M h ≤ Fintype.card V*P) (len : clock T < 2^b)
    (pos : 0 < reserve b M h) (amp : 2*((Fintype.card V)^c*T) ≤ 2^r)
    (hit : 2*((Fintype.card V)^c*T)*(r*(10*M^2)) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    (Fintype.card V)^c * (bad U fun us => ∀ i < T,
      Result E (G i) (F i) (J i) x a h M (reserve b M h) P (clock (i+1)) us).card ≤ U.card := by
  intro U
  let n := Fintype.card V
  let R := fun i => Result E (G i) (F i) (J i) x a h M (reserve b M h) P (clock (i+1))
  let failures := fun i => bad U (R i)
  by_cases hT : 0 < T
  · have sub : bad U (fun us => ∀ i < T, R i us) ⊆ (range T).biUnion failures := by
      intro us m
      obtain ⟨e,w⟩ := mem_bad_iff.mp m
      push Not at w
      obtain ⟨i,z,no⟩ := w
      exact mem_biUnion.mpr ⟨i,mem_range.mpr z,mem_bad_iff.mpr ⟨e,no⟩⟩
    apply Nat.le_of_mul_le_mul_left _ hT
    rw [← Nat.mul_assoc,Nat.mul_comm T (Fintype.card V ^ c)]
    apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
    rw [mul_sum]
    have estimate (i) (hi : i ∈ range T) : n^c*T*(failures i).card ≤ U.card := by
      have z := mem_range.mp hi
      exact at_time E s (f _ z) (j _ z) fit
        (show clock (i+1) < 2^b by unfold clock at *;omega) pos amp hit
    exact (sum_le_sum estimate).trans (by simp)
  · have z : T = 0 := by omega
    simp [bad,z]

end DynamicSpanners.Regroup
