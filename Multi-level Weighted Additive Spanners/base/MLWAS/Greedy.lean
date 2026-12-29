import MLWAS.Reliable
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {T : Family V} {u B : ℕ}

def countAt (T : Family V) (v : V) := (T.filter fun A => v ∈ A).card
def rest (T : Family V) (v : V) := T.filter fun A => v ∉ A

theorem count_sum (T : Family V) : ∑ v, countAt T v = ∑ A ∈ T, A.card := by
  unfold countAt
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← card_filter]
  simp

theorem best_vertex (ne : T.Nonempty) (th : ∀ A ∈ T, k ≤ A.card)
    (hk : 0 < k) (hu : Fintype.card V ≤ u*k) :
    ∃ v, T.card ≤ u * countAt T v := by
  obtain ⟨A,hA⟩ := ne
  obtain ⟨a,_⟩ := card_pos.mp (hk.trans_le (th A hA))
  obtain ⟨v,_,high⟩ := exists_max_image univ (countAt T) ⟨a,mem_univ _⟩
  refine ⟨v,Nat.le_of_mul_le_mul_right ?_ hk⟩
  have le := sum_le_card_nsmul univ (countAt T) _ high
  rw [card_univ,smul_eq_mul,count_sum] at le
  calc
    _ = ∑ _ ∈ T, k := by simp
    _ ≤ _ := sum_le_sum th
    _ ≤ _ := le
    _ ≤ _ := (Nat.mul_le_mul_right _ hu).trans_eq (by ring)

def HitsRest (T A : Family V) (M : Finset V) :=
  A ⊆ T ∧ ∀ U ∈ T, U ∉ A → ∃ v ∈ M, v ∈ U

omit [Fintype V] in
theorem combine {A C : Family V} {M N : Finset V}
    (a : HitsRest T A M) (b : HitsRest A C N) : HitsRest T C (M ∪ N) := by
  refine ⟨b.1.trans a.1,?_⟩
  intro U hu hn
  by_cases q : U ∈ A
  · obtain ⟨v,hv,t⟩ := b.2 _ q hn
    exact ⟨v,mem_union_right _ hv,t⟩
  obtain ⟨v,hv,t⟩ := a.2 _ hu q
  exact ⟨v,mem_union_left _ hv,t⟩

theorem take_steps (th : ∀ A ∈ T, k ≤ A.card) (hk : 0 < k)
    (hu : Fintype.card V ≤ u*k) (j : ℕ) :
    ∃ M A, HitsRest T A M ∧ M.card ≤ j ∧ (u+j)*A.card ≤ u*T.card := by
  induction j with
  | zero => exact ⟨∅,T,⟨Subset.rfl,fun _ h m => (m h).elim⟩,by simp⟩
  | succ j ih =>
    obtain ⟨M,A,r,m,b⟩ := ih
    rcases A.eq_empty_or_nonempty with e|ne
    · subst A; exact ⟨M,∅,r,m.trans (Nat.le_succ _),by simp⟩
    obtain ⟨v,hv⟩ := best_vertex ne (fun a ha => th a (r.1 ha)) hk hu
    have q : HitsRest A (rest A v) {v} := by
      refine ⟨filter_subset ..,fun U h hn => ⟨v,mem_singleton_self _,?_⟩⟩
      by_contra n
      exact hn (mem_filter.mpr ⟨h,n⟩)
    refine ⟨_,_,combine r q,(card_union_le ..).trans (by simp; omega),?_⟩
    have e : countAt A v + (rest A v).card = A.card :=
      card_filter_add_card_filter_not (s := A) fun U => v ∈ U
    have l := Nat.mul_le_mul_left j (card_le_card q.1)
    have d := congrArg (u * ·) e
    rw [Nat.mul_add] at d
    rw [Nat.add_mul] at b
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega

theorem greedy (th : ∀ A ∈ T, k ≤ A.card) (hk : 0 < k)
    (hu : Fintype.card V ≤ u*k) (hu' : 0 < u) (j : ℕ) :
    ∃ M A, HitsRest T A M ∧ M.card ≤ j*u ∧ 2^j*A.card ≤ T.card := by
  induction j with
  | zero => exact ⟨∅,T,⟨Subset.rfl,fun _ h m => (m h).elim⟩,by simp⟩
  | succ j ih =>
    obtain ⟨M,A,r,m,b⟩ := ih
    obtain ⟨N,C,q,n,c⟩ := take_steps (fun a ha => th a (r.1 ha)) hk hu u
    have l : 2*C.card ≤ A.card := Nat.le_of_mul_le_mul_left (by
      rw [← mul_assoc,show u*2 = u+u by omega]; exact c) hu'
    refine ⟨_,_,combine r q,(card_union_le ..).trans (by rw [Nat.succ_mul]; omega),?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ l).trans b

def hubBits (V : Type) [Fintype V] := bits (Fintype.card V * Fintype.card V)

theorem cover_sets (th : ∀ A ∈ T, B*k ≤ A.card) (size : T.card ≤ Fintype.card V * Fintype.card V)
    (hk : 0 < k) (hb : 0 < B) (square : Fintype.card V ≤ B*B) :
    ∃ M : Finset V, M.card*k ≤ hubBits V*(2*B) ∧ ∀ A ∈ T, ∃ v ∈ M, v ∈ A := by
  rcases T.eq_empty_or_nonempty with e|ne
  · subst T; exact ⟨∅,by simp⟩
  obtain ⟨A,ha⟩ := ne
  have le := (th A ha).trans ((card_le_univ A).trans square)
  have kk := Nat.le_of_mul_le_mul_left le hb
  let u := B/k+1
  have hu : B ≤ u*k := (Nat.lt_mul_div_succ B hk).le.trans_eq (mul_comm ..)
  have hi : u*k ≤ 2*B := by
    unfold u; rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self B k
    omega
  have n : Fintype.card V ≤ u*(B*k) := square.trans
    ((Nat.mul_le_mul_left _ hu).trans_eq (by ring))
  obtain ⟨M,C,q,m,h⟩ := greedy th (by positivity) n (Nat.succ_pos _) (hubBits V)
  have bound : 2^(hubBits V)*C.card < 2^(hubBits V) :=
    (h.trans size).trans_lt (pow_bits _)
  have ce : C = ∅ := by
    by_contra he
    exact bound.not_ge (Nat.le_mul_of_pos_right _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  refine ⟨M,(Nat.mul_le_mul_right k m).trans ?_,fun U hU => q.2 U hU (by simp [ce])⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hi

end
end MLWAS.Repair
