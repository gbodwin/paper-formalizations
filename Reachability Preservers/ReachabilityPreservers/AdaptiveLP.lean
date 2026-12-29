import ReachabilityPreservers.Fresh
namespace ReachabilityPreservers.Rounding
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V]
  {G Q B A P : Graph V} {w a z : ℕ} {L : Offers V}

/-- Distribution only. Flat repeats each occurrence equally. Sampling a run
uses the local law L Q directly with independent draws at successive nodes. -/
def run (L : Offers V) : ℕ → Graph V → Multiset (Graph V)
  | 0, _ => {∅}
  | f+1, Q =>
    if Q = ∅ then Multiset.replicate (common L^(f+1)) ∅ else
    (flat L Q).bind fun B => (run L f (Q \ served Q B)).map fun A => B ∪ A

theorem size (L : Offers V) (f : ℕ) (Q : Graph V) :
    (run L f Q).card = common L^f := by
  induction f generalizing Q with
  | zero => simp [run]
  | succ f ih =>
    rw [run]
    split
    · exact Multiset.card_replicate _ _
    rw [volume _ _ (common L^f) (by intro B; rw [Multiset.card_map,ih]),flat_size,pow_succ']

def goal (G Q : Graph V) (a w : ℕ) (A : Graph V) :=
  A ⊆ G ∧ (∀ p ∈ Q, Reach A p.1 p.2) ∧ A.card*a ≤ 2*w*credit a Q.card

theorem progress (t : good G Q w B) : (Q \ served Q B).card < Q.card := by
  have b := t.1.2
  have h := card_le_card (show served Q B ⊆ Q from filter_subset _ _)
  rw [card_sdiff_of_subset (show served Q B ⊆ Q from filter_subset _ _)]
  omega

theorem combine (bound : Q.card ≤ a) (t : good G Q w B)
    (ok : goal G (Q \ served Q B) a w A) : goal G Q a w (B ∪ A) := by
  let R := Q \ served Q B
  have u : R.card < Q.card := progress t
  have y : R.card = Q.card - (served Q B).card := card_sdiff_of_subset (filter_subset _ _)
  have s := card_le_card (show served Q B ⊆ Q from filter_subset _ _)
  have inc := pay a R.card Q.card bound (by omega) u.le
  rw [show Q.card-R.card = (served Q B).card by omega] at inc
  have charge : B.card*a ≤ 2*w*(credit a Q.card-credit a R.card) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Q.card)
    calc
      _ = B.card*Q.card*a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ t.2
      _ = w*(a*(served Q B).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ inc
      _ = _ := by ring
  obtain ⟨m,l,b⟩ := ok
  refine ⟨union_subset t.1.1 m,?_,?_⟩
  · intro p hp
    by_cases v : p ∈ served Q B
    · exact liftReach subset_union_left ((Search.from_spec _ _ _).mp (mem_filter.mp v).2)
    exact liftReach subset_union_right (l p (mem_sdiff.mpr ⟨hp,v⟩))
  · have mono : credit a R.card ≤ credit a Q.card := sum_le_sum_of_subset (range_mono u.le)
    apply le_trans (Nat.mul_le_mul_right a (card_union_le B A))
    rw [add_mul]
    apply (Nat.add_le_add charge b).trans
    rw [← mul_add,Nat.sub_add_cancel mono]

def service (G P : Graph V) (w z : ℕ) (L : Offers V) :=
  ∀ Q ⊆ Density.active G P, Q.Nonempty → z*losses (good G Q w) (L Q) ≤ (L Q).card

theorem adaptive (svc : service G P w z L) (f : ℕ) (sub : Q ⊆ Density.active G P)
    (fuel : Q.card ≤ f) (bound : Q.card ≤ a) :
    z*losses (goal G Q a w) (run L f Q) ≤ f*common L^f := by
  induction f generalizing Q with
  | zero =>
    have e := card_eq_zero.mp (by omega : Q.card = 0)
    rw [run,e,show ({∅} : Multiset (Graph V)) = Multiset.replicate 1 ∅ from rfl,
      no_loss _ (by simp [goal]),mul_zero]
    exact Nat.zero_le _
  | succ f ih =>
    by_cases empty : Q = ∅
    · simp only [run,empty,↓reduceIte]
      rw [no_loss _ (by simp [goal]),mul_zero]
      exact Nat.zero_le _
    simp only [run,empty,↓reduceIte]
    have row := copies_bound (other L Q) z _ _ (svc Q sub (nonempty_iff_ne_empty.mpr empty))
    change z*losses _ (flat L Q) ≤ (flat L Q).card at row
    apply le_trans (mix _ _ (good G Q w) _ (common L^f) f z
      (by intro B; rw [Multiset.card_map,size]) ?_)
    · apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ row) _).trans
      rw [flat_size,pow_succ]
      exact le_of_eq (by ring)
    intro B t
    have h := progress t
    have j := ih (Q := Q \ served Q B) (sdiff_subset.trans sub) (by omega) (by omega)
    exact (Nat.mul_le_mul_left z (push (p := goal G (Q \ served Q B) a w) (q := goal G Q a w)
      (fun A => B ∪ A) (run L f (Q \ served Q B)) (fun A => combine (A := A) bound t))).trans j

theorem final_bound (svc : service G P w z L) {b : ℕ} (l : P.card ≤ 2^b) :
    let Y := run L P.card (Density.active G P)
    z*Joint.losses G P Y (2*w*(b+1)) ≤ P.card*Y.card := by
  classical
  let Y := run L P.card (Density.active G P)
  have le : (Density.active G P).card ≤ P.card :=
    card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have h := adaptive svc P.card (by rfl) le (le.trans l)
  have s : Y.card = common L^P.card := size _ _ _
  change z*Joint.losses G P Y _ ≤ P.card*Y.card
  rw [s]
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro A bad ok
  apply bad
  refine ⟨⟨ok.1,fun p hp path => ?_⟩,Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^b)⟩
  · by_cases eq : p.1 = p.2
    · rw [eq]
    exact ok.2.1 p (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,(Search.from_spec _ _ _).mpr path⟩,eq⟩)
  · rw [mul_assoc (2*w)]
    exact ok.2.2.trans (Nat.mul_le_mul_left _ (Density.cap _ _ _ (le.trans l)))
end ReachabilityPreservers.Rounding
