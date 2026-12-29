import PairEight.Trial
open Finset
namespace WA.Exec.Nine
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {p : V × V}
local notation "n" => Fintype.card V

def choose (P : Finset (V × V)) (q : ℕ) (T : V × V → Finset V) :=
  Pair.cover T (3072*q^2) #P (vertices V) P

def missed (P : Finset (V × V)) (q : ℕ) (T : V × V → Finset V) :=
  P.filter fun p => n ≤ 6*q^2*#(T p) ∧ Disjoint (choose P q T) (T p)

theorem choose_spec (hn : 0 < n) (pos : 0 < #P) (q : ℕ) (T : V × V → Finset V) :
    #(choose P q T) ≤ 3072*q^2 ∧ 512*#(missed P q T) ≤ #P := by
  let U := missed P q T
  obtain ⟨bound,left⟩ := Pair.cover_spec T (3072*q^2) #P (vertices V) P
  rw [mul_comm #P] at bound
  refine ⟨Nat.le_of_mul_le_mul_right bound pos,?_⟩
  have bad (p) (hp : p ∈ U) := (mem_filter.mp hp).2
  have le : ∀ x, 3072*q^2*#(Pair.hits T U x) ≤ #P :=
    fun x => left U (filter_subset ..) (fun p h => (bad p h).2) x (by simp [vertices])
  have eq : ∑ p ∈ U, #(T p) = ∑ x : V, #(Pair.hits T U x) := by
    calc
      _ = ∑ p ∈ U, ∑ x : V, if x ∈ T p then 1 else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp [Pair.hits]
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = 512 * ∑ _p ∈ U, n := by simp [U]; ring
    _ ≤ 512 * ∑ p ∈ U, 6*q^2*#(T p) := Nat.mul_le_mul_left _
      (sum_le_sum (fun p h => (bad p h).1))
    _ = ∑ x : V, 3072*q^2*#(Pair.hits T U x) := by rw [← mul_sum,eq,← mul_sum]; ring
    _ ≤ n*#P := by simpa using sum_le_sum (s := (univ : Finset V)) (fun x _ => le x)

def roots (N : Network V) (P : Finset (V × V)) (q : ℕ) :=
  choose P q (fun p => (order N q p).lhs) ∪ choose P q (fun p => (order N q p).rhs)

def fallback (N : Network V) (P : Finset (V × V)) (q : ℕ) := trial N P q (roots N P q)

theorem fallback_spec (N : Network V) (hn : 0 < n) (pos : 0 < #P) (hq : 0 < q) (hp : #P ≤ q^4) :
    let H := fallback N P q
    H ⊆ N.E ∧ #H ≤ 563*n*q ∧ 256*#(remaining N P H) ≤ #P := by
  let L := fun p => (order N q p).lhs
  let M := fun p => (order N q p).rhs
  let R := roots N P q
  obtain ⟨sl,bl⟩ := choose_spec hn pos q L
  obtain ⟨sr,br⟩ := choose_spec hn pos q M
  have sz : #R ≤ (80*q)^2 :=
    (card_union_le ..).trans ((Nat.add_le_add sl sr).trans (by rw [mul_pow]; omega))
  have cost : #((Exec.solve N R).graph) ≤ 560*n*q := by
    have h := (Eight.charge_size N R).trans (Nat.mul_le_mul_left _ sz)
    rw [← mul_pow,show 7*n*(80*q) = 560*n*q by ring] at h
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  have incl := trial_sub N hp R
  refine ⟨incl,(card_union_le ..).trans ((Nat.add_le_add (base_spec N hp).2 cost).trans
    (by apply le_of_eq; ring)),?_⟩
  have sub : remaining N P (fallback N P q) ⊆ missed P q L ∪ missed P q M := by
    intro p h
    obtain ⟨mem,bad⟩ := (remain_iff incl).mp h
    rcases benefits N hq mem with ok|⟨cl,cr,hit⟩
    · exact (bad (ok R)).elim
    by_cases a : Disjoint R (L p)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,cl,a.mono_left subset_union_left⟩)
    have b : Disjoint R (M p) := by
      by_contra e
      exact bad (hit R a e)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,cr,b.mono_left subset_union_right⟩)
  have le := (card_le_card sub).trans (card_union_le ..)
  change 256*#(remaining N P (fallback N P q)) ≤ #P
  omega

end WA.Exec.Nine
