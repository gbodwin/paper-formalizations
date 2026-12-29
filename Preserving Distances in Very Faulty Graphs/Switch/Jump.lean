import VeryFaulty.Oracle
namespace VeryFaulty.Unit.Switch
open Finset
open scoped Classical
variable {V R : Type} {k b : ℕ}
def Near (n a c : ℕ) := a ≤ c+n ∧ c ≤ a+n

/-- An edge with a large change in its own coordinate. All the other
coordinates change by at most one. -/
def Jump (φ : R → V → ℕ) (k : ℕ) (r : R) (u v : V) :=
  φ r u + 2*k < φ r v ∧ ∀ s, s ≠ r → Near 1 (φ s u) (φ s v)

variable (φ : R → V → ℕ) (E : Finset R)
noncomputable def bad (w : V) (i : ℕ) (v : V) :=
  E.filter (fun r => ¬ Near i (φ r w) (φ r v))

theorem step {w u v : V} {i : ℕ} {r : R}
    (p : ∀ s, s ≠ r → Near 1 (φ s u) (φ s v)) (h : (bad φ E w i u).card ≤ i) :
    (bad φ E w (i+1) v).card ≤ i+1 := by
  have sub : bad φ E w (i+1) v ⊆ insert r (bad φ E w i u) := by
    intro s hs
    obtain ⟨a,c⟩ := mem_filter.mp hs
    by_cases e : s = r
    · exact mem_insert.mpr (.inl e)
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨a,?_⟩))
    have := p s e
    unfold Near at *
    omega
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

def touches (u v : R → V) (w : V) (r : R) := u r = w ∨ v r = w
theorem smallDegree (u v : R → V) (X : Finset V) (hx : X.Nonempty)
    (hk : 0 < k) (size : X.card < b^k)
    (edges : ∀ r ∈ E, u r ∈ X ∧ v r ∈ X ∧ Jump φ k r (u r) (v r)) :
    ∃ w ∈ X, (E.filter (touches u v w)).card ≤ 2*k*b := by
  by_contra! deg
  obtain ⟨w,hw⟩ := hx
  let B := fun i => X.filter fun x => (bad φ E w i x).card ≤ i
  have grow (i) (hi : i < k) : (B i).card*b ≤ (B (i+1)).card := by
    let S := (B (i+1)).biUnion (bad φ E w (i+1))
    have inside (x : V) (h : x ∈ B i) (r : R) (hr : r ∈ E) (e : touches u v x r) : r ∈ S := by
      have l := (mem_filter.mp h).2
      obtain ⟨a,c,j,p⟩ := edges r hr
      have reach : u r ∈ B (i+1) ∧ v r ∈ B (i+1) := by
        have rev : ∀ s, s ≠ r → Near 1 (φ s (v r)) (φ s (u r)) := fun s ne => (p s ne).symm
        rcases e with rfl|rfl
        · exact ⟨mem_filter.mpr ⟨a,step φ E (r := r) (fun _ _ => by unfold Near; omega) l⟩,
            mem_filter.mpr ⟨c,step φ E p l⟩⟩
        · exact ⟨mem_filter.mpr ⟨a,step φ E rev l⟩,
            mem_filter.mpr ⟨c,step φ E (r := r) (fun _ _ => by unfold Near; omega) l⟩⟩
      by_cases low : Near (i+1) (φ r w) (φ r (u r))
      · exact mem_biUnion.mpr ⟨_,reach.2,mem_filter.mpr ⟨hr,by unfold Near at *; omega⟩⟩
      exact mem_biUnion.mpr ⟨_,reach.1,mem_filter.mpr ⟨hr,low⟩⟩
    have le : (B i).card*(2*k*b) ≤ S.card*2 := by
      calc
        _ = ∑ _x ∈ B i, 2*k*b := by simp
        _ ≤ ∑ x ∈ B i, (E.filter (touches u v x)).card :=
          sum_le_sum fun x h => (deg x (mem_filter.mp h).1).le
        _ ≤ ∑ x ∈ B i, (S.filter (touches u v x)).card := by
          apply sum_le_sum
          intro x h
          apply card_le_card
          intro r hr
          obtain ⟨a,c⟩ := mem_filter.mp hr
          exact mem_filter.mpr ⟨inside x h r a c,c⟩
        _ = ∑ r ∈ S, ((B i).filter fun x => touches u v x r).card := by
          simp only [card_filter]
          exact sum_comm
        _ ≤ ∑ _r ∈ S, 2 := by
          apply sum_le_sum
          intro r _
          have sub : ((B i).filter fun x => touches u v x r) ⊆ {u r,v r} := by
            intro x h
            simpa [touches,eq_comm] using (mem_filter.mp h).2
          exact (card_le_card sub).trans (card_le_two)
        _ = _ := by simp
    have ub : S.card ≤ (B (i+1)).card*k := card_biUnion_le_card_mul _ _ _ (fun x h =>
      ((mem_filter.mp h).2).trans hi)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k by omega)
    nlinarith [Nat.mul_le_mul_right 2 ub]
  have many (i : ℕ) (hi : i ≤ k) : b^i ≤ (B i).card := by
    induction i with
    | zero =>
      rw [pow_zero]
      apply card_pos.mpr
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [bad,Near]⟩⟩
    | succ j ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (grow _ hi)
  exact size.not_ge ((many k le_rfl).trans (card_le_card (filter_subset _ _)))

theorem exceptional (X : Finset V) (hk : 0 < k) (size : X.card < b^k)
    (edges : ∀ r ∈ E, ∃ u ∈ X, ∃ v ∈ X, Jump φ k r u v) :
    E.card ≤ X.card*(2*k*b) := by
  induction X using Finset.strongInductionOn generalizing E with
  | _ X ih =>
  by_cases empty : E = ∅
  · simp [empty]
  obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨z,hz,_⟩ := edges r hr
  let _ : Nonempty V := ⟨z⟩
  have pick (s) : ∃ u v, s ∈ E → u ∈ X ∧ v ∈ X ∧ Jump φ k s u v := by
    by_cases h : s ∈ E
    · obtain ⟨a,u,b,v,c⟩ := edges s h
      exact ⟨a,b,fun _ => ⟨u,v,c⟩⟩
    exact ⟨z,z,fun e => (h e).elim⟩
  choose u v spec using pick
  obtain ⟨w,hw,l⟩ := smallDegree φ E u v X ⟨z,hz⟩ hk size spec
  have step := ih (X.erase w) (erase_ssubset hw) (E.filter fun r => ¬touches u v w r)
    (lt_of_le_of_lt (card_le_card (erase_subset _ _)) size) (by
      intro s h
      obtain ⟨m,e⟩ := mem_filter.mp h
      obtain ⟨a,c,g⟩ := spec s m
      exact ⟨_,mem_erase.mpr ⟨fun t => e (.inl t),a⟩,_,mem_erase.mpr ⟨fun t => e (.inr t),c⟩,g⟩)
  rw [← card_filter_add_card_filter_not (touches u v w),← card_erase_add_one hw,add_mul,one_mul]
  omega
end VeryFaulty.Unit.Switch
