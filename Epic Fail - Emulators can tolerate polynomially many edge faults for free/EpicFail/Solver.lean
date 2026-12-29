import EpicFail.DoubleCut

namespace EpicFail.Search
open EpicFail.Odd EpicFail.Cover
variable {V : Type*} [DecidableEq V] {J : Edges V} {xs : List V}
  {x v : V} {t k n : ℕ} {L : List (Sym2 V)}

def solve (J : Edges V) (xs : List V) (x v : V) (t k : ℕ) :
    ℕ → List (Sym2 V) → List (Sym2 V)
  | 0,L => L
  | fuel+1,L =>
    match test J xs x v t k L with
    | none => L
    | some (l,_) => solve J xs x v t k fuel (L ++ edges x l).dedup

def approx (J : Edges V) (xs : List V) (x v : V) (t k : ℕ) :=
  (solve J xs x v t k (J.card+1) []).toFinset

theorem loop (full : ∀ x, x ∈ xs) (ne : x ≠ v) (le : k ≤ t)
    (tr : Trace (Request J x v t k) n L.toFinset) (fuel : ℕ) (room : J.card < n+fuel) :
    let S := (solve J xs x v t k fuel L).toFinset
    Feasible (Request J x v t k) S ∧ ∃ i, Trace (Request J x v t k) i S := by
  induction fuel generalizing L n with
  | zero =>
    have hb := bounded J ne le
    have h := ((bounds hb tr).2.2 J (Cover.full hb)).trans
      (Finset.card_le_card Finset.inter_subset_right)
    omega
  | succ fuel ih =>
    simp only [solve]
    cases h : test J xs x v t k L with
    | none => exact ⟨yes full le h,n,tr⟩
    | some a =>
      obtain ⟨l,d⟩ := a
      obtain ⟨_,hd,hv⟩ := witness full ne h
      have next := tr.add hd hv
      apply ih (n := n+1) (L := (L ++ edges x l).dedup)
      · rw [List.toFinset_dedup,List.toFinset_append]
        exact next
      · omega

theorem theorem_seven_two (J : Edges V) (full : ∀ x, x ∈ xs) (ne : x ≠ v) (le : k ≤ t) :
    let S := approx J xs x v t k
    S ⊆ J ∧ Feasible (Request J x v t k) S ∧
      ∃ i ≤ J.card, Trace (Request J x v t k) i S ∧
        ∀ O, Feasible (Request J x v t k) O → i ≤ O.card ∧ S.card ≤ t * O.card := by
  have hb := bounded J ne le
  obtain ⟨feas,i,tr⟩ := loop (J := J) (L := []) (n := 0) full ne le
    (by simpa using (Trace.init (R := Request J x v t k))) (J.card+1) (by omega)
  obtain ⟨sub,size,opt⟩ := bounds hb tr
  have low : ∀ O, Feasible (Request J x v t k) O → i ≤ O.card :=
    fun O ho => (opt _ ho).trans (Finset.card_le_card Finset.inter_subset_right)
  exact ⟨sub,feas,i,low _ (Cover.full hb),tr,fun O ho =>
    ⟨low _ ho,size.trans (Nat.mul_le_mul_left _ (low _ ho))⟩⟩

end EpicFail.Search
