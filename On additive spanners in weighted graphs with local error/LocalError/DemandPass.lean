import LocalError.HitEnds
namespace LocalError.Pairwise
open Finset Ordered Network DP SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {vs : List V}

structure Pass (V : Type) where
  edges : Finset (Sym2 V)
  residual : Finset (V × V)
  slots : ℕ

def pass (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (d b m k : ℕ) : Pass V :=
  let H := seed G vs w d
  let f := memo vs P (classify G vs w H m k)
  let (R,X) := hit vs P (fun z => (f z).large) d 6 (d*(k+1))
  let (S,Y) := hit vs P (fun z => (f z).left) b 12 (d*(m+1))
  let (T,Z) := hit vs P (fun z => (f z).right) b 12 (d*(m+1))
  let U := gather vs R (DP.tree G vs w)
  let J := gather vs T (links G vs w H k S)
  ⟨H ∪ P.biUnion (fun z => (f z).paid) ∪ U.edges ∪ J.edges, X ∪ Y ∪ Z,
    (active vs P).length * scans (Fintype.card V) 0 + U.slots + J.slots⟩

variable {N : Network V} [DecidableRel N.G.Adj] {w : Sym2 V → ℚ}

theorem pass_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) (d b m k : ℕ)
    (hn : 0 < Fintype.card V)
    (ht : Fintype.card V ≤ d * (d*(k+1))) (he : Fintype.card V ≤ b * (d*(m+1)))
    (hp : P.card*m ≤ Fintype.card V*d) (hk : b*b*k ≤ Fintype.card V*d) :
    let out := pass N.G vs w P d b m k
    let H := out.edges
    let Q := out.residual
    N.Valid H ∧ H.card ≤ 21235971 * (Fintype.card V*d) ∧
      Q ⊆ P ∧ 128*Q.card ≤ P.card ∧ ∀ z ∈ P, z ∉ Q → N.Good H z 4 := by
  let H := seed N.G vs w d
  let f := memo vs P (classify N.G vs w H m k)
  let D := fun z => (f z).large
  let A := fun z => (f z).left
  let B := fun z => (f z).right
  let F := fun z => (f z).paid
  obtain ⟨hH,hc,hL⟩ := seed_spec hv hw d
  have h (z) (hz : z ∈ P) : Prepared N H d m k z (f z) := by
    unfold f
    rw [memo_spec hv _ hz]
    exact classify_spec hv hw hL m k z
  let R := (hit vs P D d 6 (d*(k+1))).1
  let X := (hit vs P D d 6 (d*(k+1))).2
  let S := (hit vs P A b 12 (d*(m+1))).1
  let Y := (hit vs P A b 12 (d*(m+1))).2
  let T := (hit vs P B b 12 (d*(m+1))).1
  let Z := (hit vs P B b 12 (d*(m+1))).2
  obtain ⟨hr,hx,hX,hD⟩ := hit_spec hv P D d 6 _ hn ht
  obtain ⟨hs,hy,hY,hA⟩ := hit_spec hv P A b 12 _ hn he
  obtain ⟨ht',hz,hZ,hB⟩ := hit_spec hv P B b 12 _ hn he
  let U := (gather vs R (DP.tree N.G vs w)).edges
  let J := (gather vs T (links N.G vs w H k S)).edges
  obtain ⟨hu,hU,hroot⟩ := trees_spec hv hw R
  obtain ⟨hj,hJ,hbridge⟩ := cross_spec hv hw H k S T
  let E := P.biUnion F
  have hvE : N.Valid E := by
    intro e he
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp he
    exact (h z hz).1 e hm
  let K := H ∪ E ∪ U ∪ J
  let Q := X ∪ Y ∪ Z
  change N.Valid K ∧ K.card ≤ _ ∧ Q ⊆ P ∧ 128*Q.card ≤ P.card ∧
    ∀ z ∈ P, z ∉ Q → N.Good K z 4
  refine ⟨((hH.union hvE).union hu).union hj,?_,
    union_subset (union_subset hx hy) hz,?_,?_⟩
  · have c1 := card_biUnion_le_card_mul P F (2*m) (fun z hz => (h z hz).2.1)
    have c2 : E.card ≤ 2*(Fintype.card V*d) := by
      apply c1.trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hp
    have c3 : U.card ≤ 2304*(Fintype.card V*d) := by
      apply (hU.trans (Nat.mul_le_mul_right _ hr)).trans
      exact le_of_eq (by ring)
    have c4 : J.card ≤ 21233664*(Fintype.card V*d) := by
      apply (hJ.trans (Nat.mul_le_mul_right k (Nat.mul_le_mul ht' hs))).trans
      rw [show 384*12*b*(384*12*b)*k = 21233664*(b*b*k) by ring]
      exact Nat.mul_le_mul_left _ hk
    apply (card_union_le _ _).trans
    change H.card ≤ Fintype.card V*d at hc
    have c5 := card_union_le H E
    have c6 := card_union_le (H ∪ E) U
    omega
  · unfold Q
    change 384*X.card ≤ P.card at hX
    change 384*Y.card ≤ P.card at hY
    change 384*Z.card ≤ P.card at hZ
    have c1 := card_union_le X Y
    have c2 := card_union_le (X ∪ Y) Z
    omega
  · intro z hz' hq
    simp only [Q,mem_union,not_or] at hq
    have inc : H ⊆ K := subset_union_left.trans (subset_union_left.trans subset_union_left)
    have incF : F z ⊆ K := (inUnion F hz').trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
    by_contra hbad
    rcases (h z hz').2.2 K inc incF hbad with ⟨hl,hnr⟩ | ⟨ha,hb,hnb⟩
    · obtain ⟨v,hrv,hdv⟩ := hD z hz' hq.1.1 hl
      exact hnr v hdv (hroot K (subset_union_right.trans subset_union_left) v hrv)
    · obtain ⟨a,hsa,haa⟩ := hA z hz' hq.1.2 ha
      obtain ⟨b,htb,hbb⟩ := hB z hz' hq.2 hb
      exact hnb a haa b hbb (hbridge K inc subset_union_right a hsa b htb)
end LocalError.Pairwise
