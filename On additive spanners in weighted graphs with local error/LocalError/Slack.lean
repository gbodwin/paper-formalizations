import LocalError.Plan

namespace LocalError
open Finset

theorem hitLarge {V I : Type} [Fintype V] [DecidableEq V] (P : Finset I) (A : I → Finset V)
    (b c t : ℕ) (hn : 0 < Fintype.card V) (ht : Fintype.card V ≤ b * t) :
    ∃ (R : Finset V) (Q : Finset I), R.card ≤ 384 * c * b ∧ Q ⊆ P ∧
      384*Q.card ≤ P.card ∧ ∀ z ∈ P, z ∉ Q → t ≤ c * (A z).card → ∃ v ∈ R, v ∈ A z := by
  obtain ⟨R,S,hR,hS,h,hb⟩ := cover A P (384*c*b)
  let Q := S.filter (fun z => t ≤ c * (A z).card)
  have hq : Q ⊆ S := filter_subset _ _
  refine ⟨R,Q,hR,hq.trans hS,?_,?_⟩
  · have hs : Q.card * t ≤ c * ∑ z ∈ S, (A z).card := by
      have h1 := sum_le_sum (s := Q) (fun z hz => (mem_filter.mp hz).2)
      have h2 := sum_le_sum_of_subset (f := fun z => c * (A z).card) hq
      simpa [mul_sum] using h1.trans h2
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ b*t*(384*Q.card) := Nat.mul_le_mul_right _ ht
      _ = 384*b*(Q.card*t) := by ring
      _ ≤ 384*b*(c*∑ z ∈ S, (A z).card) := Nat.mul_le_mul_left _ hs
      _ = 384*c*b*(∑ z ∈ S, (A z).card) := by ring
      _ ≤ _ := hb
  · exact fun z hz hq' ht' => h z hz (fun hs => hq' (mem_filter.mpr ⟨hs,ht'⟩))

namespace Network
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Deterministic one-round +4 construction. The two endpoint root sets
may differ. Only their cross product requires connectors. -/
theorem slackFour (N : Network V) (P : Finset (V × V)) (d b m k : ℕ)
    (hn : 0 < Fintype.card V)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ b * (d*(m+1)))
    (hp : P.card*m ≤ Fintype.card V*d) (hk : b*b*k ≤ Fintype.card V*d) :
    ∃ H Q, N.Valid H ∧ H.card ≤ 21235971 * (Fintype.card V*d) ∧
      Q ⊆ P ∧ 128*Q.card ≤ P.card ∧ ∀ z ∈ P, z ∉ Q → N.Good H z 4 := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose F D A B hv hf h using plan hL m k
  obtain ⟨R,X,hr,hx,hX,hD⟩ := hitLarge P D d 6 _ hn ht
  obtain ⟨S,Y,hs,hy,hY,hA⟩ := hitLarge P A b 12 _ hn he
  obtain ⟨T,Z,ht',hz,hZ,hB⟩ := hitLarge P B b 12 _ hn he
  obtain ⟨U,hu,hU,hroot⟩ := N.chooseTrees R
  obtain ⟨J,hj,hJ,hbridge⟩ := N.chooseBridges H k S T
  let E := P.biUnion F
  let K := H ∪ E ∪ U ∪ J
  let Q := X ∪ Y ∪ Z
  refine ⟨K,Q,((hH.union (validUnion _ hv)).union hu).union hj,?_,
    union_subset (union_subset hx hy) hz,?_,?_⟩
  · have c1 := card_biUnion_le_card_mul P F (2*m) (fun z _ => hf z)
    have c2 : E.card ≤ 2*(Fintype.card V*d) := by
      apply c1.trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hp
    have c3 : U.card ≤ 2304*(Fintype.card V*d) := by
      apply (hU.trans (Nat.mul_le_mul_right _ hr)).trans
      exact le_of_eq (by ring)
    have c4 : J.card ≤ 21233664*(Fintype.card V*d) := by
      apply (hJ.trans (Nat.mul_le_mul_right k (Nat.mul_le_mul hs ht'))).trans
      rw [show 384*12*b*(384*12*b)*k = 21233664*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    apply (card_union_le _ _).trans
    have c5 := card_union_le H E
    have c6 := card_union_le (H ∪ E) U
    omega
  · unfold Q
    have c1 := card_union_le X Y
    have c2 := card_union_le (X ∪ Y) Z
    omega
  · intro z hz' hq
    simp only [Q,mem_union,not_or] at hq
    have inc : H ⊆ K := subset_union_left.trans (subset_union_left.trans subset_union_left)
    have incF : F z ⊆ K := (inUnion F hz').trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
    by_contra hbad
    rcases h z K inc incF hbad with ⟨hl,hnr⟩ | ⟨ha,hb,hnb⟩
    · obtain ⟨v,hrv,hdv⟩ := hD z hz' hq.1.1 hl
      exact hnr v hdv (hroot K (subset_union_right.trans subset_union_left) v hrv)
    · obtain ⟨a,hsa,haa⟩ := hA z hz' hq.1.2 ha
      obtain ⟨b,htb,hbb⟩ := hB z hz' hq.2 hb
      exact hnb a haa b hbb (hbridge K inc subset_union_right a hsa b htb)
end Network
end LocalError
