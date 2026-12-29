import Better.Terminal
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c : V} {P : Ledger V}
  {W : OrderPlan I}

/-- Static packing test. Every source ball has priority at most c's and
must avoid all vertices already scored at initialization. -/
def Origins (I : Initial G H a b D E K F Q₀ Z) (key : V → ℕ) (c : V) (U : Finset V) :=
  U ⊆ I.C ∧ (∀ d ∈ U, key d ≤ key c) ∧
  (∀ d ∈ U, Disjoint (I.region d) (I.score (fun _ => ∅) c)) ∧
  (U : Set V).PairwiseDisjoint I.region

theorem Generated.packing (run : Generated I W P) (hc : c ∈ I.C) :
    ∃ U, Origins I W.key c U ∧ (∀ d ∈ U, I.region d ⊆ I.score P c) ∧
      (innerPairs I P c).card ≤ U.card := by
  classical
  induction run with
  | empty =>
    exact ⟨∅,by simp [Origins],by simp,by simp [innerPairs]⟩
  | @buy B x y n prev t fx fy order av viol ih =>
    obtain ⟨U,allowed,paid,small⟩ := ih
    have mono := I.score_mono c (t.buy_mono B)
    rcases t.inner_cases B c with skip|⟨hy,growth⟩
    · exact ⟨U,allowed,fun d hd => Subset.trans (paid d hd) mono,
        (card_le_card skip).trans small⟩
    let d := W.owner x
    obtain ⟨hd,hx⟩ := W.chosen x fx
    obtain ⟨fresh,now⟩ := t.new_origin viol hc hd hx hy
    obtain ⟨sub,low,initial,disj⟩ := allowed
    have other : d ∉ U := fun mem => disjoint_left.mp fresh hx (paid d mem hx)
    refine ⟨insert d U,⟨insert_subset hd sub,?_,?_,?_⟩,?_,?_⟩
    · intro e h
      rcases mem_insert.mp h with rfl|h
      · exact order.trans (W.best y fy c hc hy)
      exact low e h
    · intro e h
      rcases mem_insert.mp h with rfl|h
      · exact Disjoint.mono_right (I.score_mono c
          (show (fun _ => ∅ : Ledger V) ≤ B by intro v; exact empty_subset _)) fresh
      exact initial e h
    · rw [coe_insert]
      exact disj.insert (fun e h _ => Disjoint.mono_right (paid e h) fresh)
    · intro e h
      rcases mem_insert.mp h with rfl|h
      · exact now
      exact Subset.trans (paid e h) mono
    rw [card_insert_of_notMem other]
    exact growth.trans (Nat.add_le_add_right small 1)

/-- Earlier charges can only suppress the available source balls. -/
theorem Origins.mass {key : V → ℕ} {U : Finset V} (h : Origins I key c U) :
    ∑ d ∈ U, (I.region d).card ≤ Fintype.card V - (I.score (fun _ => ∅) c).card := by
  classical
  have sub : U.biUnion I.region ⊆ univ \ I.score (fun _ => ∅) c := by
    intro z hz
    obtain ⟨d,hd,hit⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (h.2.2.1 d hd) hit⟩
  have bound := card_le_card sub
  rwa [card_biUnion h.2.2.2,card_sdiff_of_subset (subset_univ _),card_univ] at bound

theorem Origins.avoid {key : V → ℕ} {U : Finset V} (h : Origins I key c U) (hc : c ∈ I.C) :
    c ∉ U := by
  intro hit
  have own : c ∈ I.score (fun _ => ∅) c :=
    Initial.scored.mpr ⟨c,center,c,hc,center,c,center,0,by simp,.zero⟩
  exact disjoint_left.mp (h.2.2.1 c hit) center own

def SparseOrigins (I : Initial G H a b D E K F Q₀ Z) (key : V → ℕ) (c : V) : Prop :=
  ∀ U, Origins I key c U → U.card^2 ≤ (I.region c).card*E^2

theorem sparse_by_count {key : V → ℕ} (hc : c ∈ I.C)
    (few : (I.C.card-1)^2 ≤ (I.region c).card*E^2) : SparseOrigins I key c := by
  classical
  intro U h
  apply le_trans _ few
  apply Nat.pow_le_pow_left
  have lt := card_le_card (insert_subset hc h.1)
  rw [card_insert_of_notMem (h.avoid hc)] at lt
  omega

theorem sparse_by_volume {key : V → ℕ} {M : ℕ} (pos : 0 < M)
    (large : ∀ d ∈ I.C, key d ≤ key c → M ≤ (I.region d).card)
    (space : (Fintype.card V - (I.score (fun _ => ∅) c).card)^2 ≤
      (I.region c).card*E^2*M^2) : SparseOrigins I key c := by
  intro U h
  have cost : U.card*M ≤ Fintype.card V - (I.score (fun _ => ∅) c).card := by
    apply le_trans _ h.mass
    simpa using (sum_le_sum (s := U) (f := fun _ => M) (g := fun d => (I.region d).card)
      fun d hd => large d (h.1 hd) (h.2.1 d hd))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left cost _).trans space

theorem Generated.residual_bound (run : Generated I W P) (hc : c ∈ I.C)
    (sparse : SparseOrigins I W.key c) :
    (innerPairs I P c).card^2 ≤ (I.region c).card*E^2 := by
  obtain ⟨U,orig,_,cnt⟩ := run.packing hc
  exact (Nat.pow_le_pow_left cnt _).trans (sparse U orig)

end Better.Balls
