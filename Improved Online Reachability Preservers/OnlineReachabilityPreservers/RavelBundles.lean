import OnlineReachabilityPreservers.RavelSupport

/-! A matching of size D+1 can be witnessed on at most 8(D+1)
other paths. Extract many such witnesses on disjoint sets of paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
variable {n p D L h r : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}
    {x : Fin n} {B : Finset (Fin p)}

/-- The parent is always kept. Suppress all rows outside S and the parent. -/
def bundle (rows : Fin p → List (Fin n)) (L D : ℕ) (i : Fin p) (x : Fin n)
    (S : Finset (Fin p)) : Prop :=
  S.Nonempty ∧ S.card ≤ 8*(D+1) ∧ i ∉ S ∧
  D < width (mute rows (univ \ insert i S)) L i x

theorem bundle_away (on : i ∉ B) (rich : D < width (mute rows B) L i x) :
    ∃ S, bundle rows L D i x S ∧ Disjoint S B := by
  have hit : ∃ s, Matching (mute rows B) L i x s ∧ D < s.card := by
    by_contra! no
    exact rich.not_ge (width_le no)
  obtain ⟨s,m,large⟩ := hit
  obtain ⟨u,sub,eq⟩ := exists_subset_card_eq (show D+1 ≤ s.card from large)
  choose! f spec using fun a ha => (m.via a ha).support on
  let S := u.biUnion f
  have union {a} (ha : a ∈ u) : f a ⊆ S := fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
  have small : S.card ≤ 8*(D+1) := by
    refine card_biUnion_le.trans ((sum_le_sum fun a ha => (spec a (sub ha)).2.1).trans ?_)
    simp [eq,mul_comm]
  have off : i ∉ S := by
    intro mem
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp mem
    exact (spec a (sub ha)).2.2.1 h
  have avoid : Disjoint S B := by
    apply disjoint_left.mpr
    intro j mem hb
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp mem
    exact disjoint_left.mp (spec a (sub ha)).2.2.2.1 h hb
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < u.card)
  refine ⟨S,⟨(spec a (sub ha)).1.mono (union ha),small,off,?_⟩,avoid⟩
  let out := mute rows (univ \ insert i S)
  have keep : out i = rows i := active rows (by simp)
  have match' : Matching out L i x u := by
    constructor
    · intro z hz
      exact (spec z (sub hz)).2.2.2.2 out keep fun j hj =>
        active rows (by simp [union hz hj])
    · exact m.left.mono sub
    intro z hz b hb same
    apply m.right (sub hz) (sub hb)
    simpa only [destination,active rows on,keep] using same
  exact (show D < u.card by omega).trans_le (le_width match')

def packed (rows : Fin p → List (Fin n)) (L D r : ℕ) (i : Fin p) (x : Fin n) :=
  ∃ T : Finset (Finset (Fin p)), T.card = r ∧ (∀ S ∈ T, bundle rows L D i x S) ∧
    (T : Set (Finset (Fin p))).PairwiseDisjoint id

/-- Resisting h local row exceptions forces a packing of whole matchings,
with the parent as the only row that two certificates may share. -/
theorem packed_of_unshielded (hard : ¬ shielded rows Prod.fst L h D (i,x))
    (enough : r*(8*(D+1)) ≤ h) : packed rows L D (r+1) i x := by
  have next (A : Finset (Fin p)) (off : i ∉ A) (few : A.card ≤ h) :
      ∃ S, bundle rows L D i x S ∧ Disjoint S A := by
    exact bundle_away off (lt_of_not_ge fun le => hard ⟨A,off,few,le⟩)
  induction r with
  | zero =>
    obtain ⟨S,ok,_⟩ := next ∅ (by simp) (by simp)
    exact ⟨{S},by simp,by simpa using ok,by simp⟩
  | succ r ih =>
    obtain ⟨T,size,all,apart⟩ := ih (by rw [Nat.succ_mul] at enough; omega)
    let A := T.biUnion id
    have off : i ∉ A := by
      intro mem
      obtain ⟨S,hS,hit⟩ := mem_biUnion.mp mem
      exact (all S hS).2.2.1 hit
    have few : A.card ≤ h := by
      refine card_biUnion_le.trans ((sum_le_sum fun S hS => (all S hS).2.1).trans ?_)
      simpa [size] using enough
    obtain ⟨S,ok,d⟩ := next A off few
    have dis (U) (hu : U ∈ T) : Disjoint S U :=
      d.mono_right (fun _ m => mem_biUnion.mpr ⟨U,hu,m⟩)
    have fresh : S ∉ T := fun mem => ok.1.ne_empty (disjoint_self.mp (dis S mem))
    refine ⟨insert S T,(card_insert_of_notMem fresh).trans (congrArg Nat.succ size),?_,?_⟩
    · intro U hu
      rcases mem_insert.mp hu with rfl|m
      · exact ok
      exact all U m
    intro U hu V hv ne
    rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
    · exact (ne rfl).elim
    · exact dis _ b
    · exact (dis _ a).symm
    exact apart a b ne

end OnlineReachabilityPreservers.Ravel
