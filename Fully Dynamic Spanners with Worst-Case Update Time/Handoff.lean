import HandoffSystem
namespace DynamicSpanners.Regroup.Link
open Finset Buffered
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V]

def Good (E : ℕ → Edge V) (x a h M b P i : ℕ) (us : List (List V)) :=
  let H := result (a*(a*h^2)) (a*h^2) x (reserve b M h) P E i us
  Spanner 5 (graph E i) H ∧ H.card ≤ 25*M^2*h^2

theorem one (E : ℕ → Edge V) {x a h M b P i r N : ℕ}
    (s : Scale (Fintype.card V) x a h M)
    (fit : a*(a*h^2)*reserve b M h ≤ Fintype.card V*P) (len : clock i < 2^b)
    (pos : 0 < reserve b M h) (amp : 2*N ≤ 2^r) (hit : 2*N*(r*(10*M^2)) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    N * (bad U (Good E x a h M b P i)).card ≤ U.card := by
  intro U
  let d := a*h^2
  let K := a*d
  let B := reserve b M h
  let m := history K d E i
  let F := m.1.book K
  let J := m.2.book K
  have hp : 0 < K := Nat.mul_pos s.ap (Nat.mul_pos s.ap (Nat.pow_pos s.hp))
  obtain ⟨f,j⟩ := from_history d E hp i
  have price : 2*(b*(4*draws (Fintype.card V) x d)) ≤ B := by
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left b
      (Nat.mul_le_mul_left 4 (palette s)))).trans (le_of_eq (by unfold B reserve; ring))
  obtain ⟨z,y,_⟩ := counts s f j
  have c : (F ∪ J).card ≤ 10*M^2 := by
    apply (card_union_le ..).trans
    exact (Nat.add_le_add z y).trans (le_of_eq (by ring))
  have bound := reliability (tags K d E) d x B (F ∪ J) (clock i) b r 2 N len pos price amp
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)).trans hit)
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro us m'
  obtain ⟨e,no⟩ := mem_bad_iff.mp m'
  refine mem_bad_iff.mpr ⟨e,fun yes => no ?_⟩
  have agree := served_eq d x B P E hp fit i us yes
  have ready := selected (tags K d E) d x B yes
  change Spanner 5 (graph E i) (result K d x B P E i us) ∧
    (result K d x B P E i us).card ≤ _
  rw [agree]
  exact compiled s f j _ ready.2

omit [Fintype V] [LinearOrder V] in
theorem copy_count {U : Finset (List V)} {r : ℕ} {us : List (List V)}
    (m : us ∈ copies U r) : us.length = r := by
  induction r generalizing us with
  | zero => simp [copies] at m;subst us;rfl
  | succ r ih =>
    rw [copies] at m
    obtain ⟨⟨u,v⟩,a,rfl⟩ := mem_map.mp m
    exact congrArg Nat.succ (ih (mem_product.mp a).2)

/-- Empty-start machine on an arbitrary fixed arc stream. No supplied
layout history, worker trace, hitting set or dispatch assumption. -/
theorem integrated (E : ℕ → Edge V) {x a h M b P r T c : ℕ}
    (s : Scale (Fintype.card V) x a h M)
    (fit : a*(a*h^2)*reserve b M h ≤ Fintype.card V*P) (len : clock T < 2^b)
    (pos : 0 < reserve b M h) (amp : 2*((Fintype.card V)^c*T) ≤ 2^r)
    (hit : 2*((Fintype.card V)^c*T)*(r*(10*M^2)) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    let K := a*(a*h^2)
    let d := a*h^2
    (∀ us ∈ U, ∀ i, let q := steps K d x (reserve b M h) P E us i
      q.master.1.graph = graph E i ∧ billed K d P q (E i) = 91*r*(1+P)) ∧
    (Fintype.card V)^c * (bad U fun us => ∀ i < T,
      Good E x a h M b P (i+1) us).card ≤ U.card := by
  intro U K d
  constructor
  · intro us m i q
    rw [←copy_count m]
    exact cost d x _ P E (Nat.mul_pos s.ap (Nat.mul_pos s.ap (Nat.pow_pos s.hp))) us i
  let n := Fintype.card V
  let R := fun i => Good E x a h M b P (i+1)
  let failures := fun i => bad U (R i)
  by_cases hT : 0 < T
  · have sub : (bad U fun us => ∀ i < T, R i us) ⊆ (range T).biUnion failures := by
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
      have := mem_range.mp hi
      exact one E s fit (show clock (i+1) < 2^b by unfold clock at *;omega) pos amp hit
    exact (sum_le_sum estimate).trans (by simp)
  · have z : T = 0 := by omega
    simp [bad,z]
end DynamicSpanners.Regroup.Link
