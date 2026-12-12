import OnlineReachabilityPreservers.RavelResistant

/-! Counting earlier arrivals among the supports of the surviving
certificates. No assignment of one common witness to two bundles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
variable {n p L D r t : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

private def earlierRows (rows : Fin p → List (Fin n)) (i : Fin p) (S : Finset (Fin p)) :=
  S.filter fun j => j < i ∧ rows j ≠ []

private theorem fee {S : Finset (Fin p)} (ok : bundle rows L D i x S)
    (unique : ∀ ⦃a b u v⦄, a ≠ b → u ∈ rows a → u ∈ rows b → v ∈ rows a → v ∈ rows b → u = v) :
    D+1 ≤ (earlierRows rows i S).card := by
  let a := mute rows (univ \ insert i S)
  have sub (j) : (a j).Sublist (rows j) := List.filter_sublist
  have hit : ∃ s, Matching a L i x s ∧ D < s.card := by
    by_contra! no
    exact ok.2.2.2.not_ge (width_le no)
  obtain ⟨s,m,large⟩ := hit
  have closes (z) (hz : z ∈ s) : ∃ j ∈ earlierRows rows i S, z.2 ∈ rows j ∧ z.2 ∈ rows i := by
    obtain ⟨_,_,_,_,_,_,_,start⟩ := m.via z hz
    obtain ⟨before,_,j,_,_,_,_,last,lt⟩ := start
    have inA : z.2 ∈ a j := last.2.1
    have member := (sub j).subset inA
    have alive : j ∉ univ \ insert i S := of_decide_eq_true (List.mem_filter.mp inA).2
    have row : j ∈ S := by simpa [lt.ne] using alive
    exact ⟨j,mem_filter.mpr ⟨row,lt,List.ne_nil_of_mem member⟩,member,(sub i).subset before.1⟩
  have : Nonempty (Fin p) := ⟨i⟩
  choose! f spec using closes
  refine large.trans_le (card_le_card_of_injOn f (fun z hz => (spec z hz).1) ?_)
  intro z hz u hu e
  have hu' := (spec u hu).2.1
  rw [← e] at hu'
  have lt := (mem_filter.mp (spec z hz).1).2.1
  have same := unique lt.ne (spec z hz).2.1 (spec z hz).2.2 hu' (spec u hu).2.2
  apply m.right hz hu
  simp only [destination,same]

theorem packed_earlier (rich : packed rows L D r i x)
    (unique : ∀ ⦃a b u v⦄, a ≠ b → u ∈ rows a → u ∈ rows b → v ∈ rows a → v ∈ rows b → u = v) :
    ∃ S : Finset (Fin p), r*(D+1) ≤ S.card ∧ ∀ j ∈ S, j < i ∧ rows j ≠ [] := by
  obtain ⟨T,size,all,apart⟩ := rich
  have dis : (T : Set (Finset (Fin p))).PairwiseDisjoint (earlierRows rows i) := by
    intro a ha b hb ne
    exact (apart ha hb ne).mono (filter_subset ..) (filter_subset ..)
  refine ⟨T.biUnion (earlierRows rows i),?_,?_⟩
  · rw [card_biUnion dis]
    simpa [size] using sum_le_sum (s := T) (fun S hS => fee (all S hS) unique)
  intro j hj
  obtain ⟨S,_,on⟩ := mem_biUnion.mp hj
  exact (mem_filter.mp on).2

theorem resistant_arrival
    (unique : ∀ ⦃a b u v⦄, a ≠ b → u ∈ rows a → u ∈ rows b → v ∈ rows a → v ∈ rows b → u = v)
    (hit : x ∈ resistant rows D r t i) : t*((r+1)*(D+1)) ≤ i.val := by
  induction t generalizing i x with
  | zero => simp
  | succ u ih =>
    let a := resistant rows D r u
    have sub := resistant_sub rows D r u
    have match' : packed a (total a/p) D (r+1) i x := of_decide_eq_true (List.mem_filter.mp hit).2
    obtain ⟨S,rich,closes⟩ := packed_earlier match'
      (fun {a b _ _} ne u v w z => unique ne ((sub a).subset u) ((sub b).subset v)
        ((sub a).subset w) ((sub b).subset z))
    have into : (S : Set (Fin p)).MapsTo (fun j => j.val) ↑(Ico (u*((r+1)*(D+1))) i.val) := by
      intro j hj
      obtain ⟨lt,ne⟩ := closes j hj
      obtain ⟨_,hy⟩ := List.exists_mem_of_ne_nil _ ne
      exact mem_Ico.mpr ⟨ih hy,lt⟩
    have le := card_le_card_of_injOn (fun j : Fin p => j.val) into Fin.val_injective.injOn
    rw [Nat.card_Ico] at le
    rw [Nat.succ_mul]
    have pos : 0 < (r+1)*(D+1) := by positivity
    omega

end OnlineReachabilityPreservers.Ravel
