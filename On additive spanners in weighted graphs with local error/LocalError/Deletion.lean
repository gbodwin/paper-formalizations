import LocalError.Positions

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {s t : V}
  {α : ℝ} {S J : Finset (Sym2 V)} {u : Sym2 V → V} {c : ℕ}

def removed (N : Network V) (u : Sym2 V → V) (α : ℝ) (S : Finset (Sym2 V)) (e : Sym2 V) :=
  open Classical in S.filter (fun f => N.Route univ (u e) (u f) (2*α*N.w e))

omit [DecidableEq V] in
theorem mem_removed {e f : Sym2 V} :
    f ∈ N.removed u α S e ↔ f ∈ S ∧ N.Route univ (u e) (u f) (2*α*N.w e) := by
  simp [removed]

/-- One scan to identify a maximum and one to test the distances.
The counter is in candidate inspections, assuming distance lookup. -/
inductive Delete (N : Network V) (u : Sym2 V → V) (α : ℝ) :
    Finset (Sym2 V) → Finset (Sym2 V) → ℕ → Prop
  | stop : Delete N u α ∅ ∅ 0
  | step {S J : Finset (Sym2 V)} {c : ℕ} (e : Sym2 V) (he : e ∈ S) (hm : ∀ f ∈ S, N.w f ≤ N.w e)
      (tail : Delete N u α (S \ N.removed u α S e) J c) :
      Delete N u α S (insert e J) (2*S.card + c)

omit [DecidableEq V] in
theorem removed_self (ha : 0 ≤ α) {e : Sym2 V} (he : e ∈ S) : e ∈ N.removed u α S e :=
  mem_removed.mpr ⟨he,(refl _).weaken (mul_nonneg (by positivity) (N.pos _).le)⟩

theorem deletion_exists (N : Network V) (u : Sym2 V → V) (ha : 0 ≤ α)
    (S : Finset (Sym2 V)) : ∃ J c, N.Delete u α S J c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨e,he,hm⟩ := exists_max_image S N.w h
      have sub : N.removed u α S e ⊆ S := fun _ hf => (mem_removed.mp hf).1
      obtain ⟨J,c,d⟩ := ih _ (sdiff_ssubset sub ⟨e,removed_self ha he⟩)
      exact ⟨_,_,.step e he hm d⟩
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨_,_,.stop⟩

theorem Delete.sub (d : N.Delete u α S J c) : J ⊆ S := by
  induction d with
  | stop => exact Subset.rfl
  | step _ he _ _ ih => exact insert_subset he (ih.trans sdiff_subset)

theorem Delete.work (d : N.Delete u α S J c) (ha : 0 ≤ α) :
    c ≤ S.card*(S.card+1) := by
  induction d with
  | stop => simp
  | @step S J c e he _ _ ih =>
    have sub : N.removed u α S e ⊆ S := fun _ hf => (mem_removed.mp hf).1
    have lt := card_lt_card (sdiff_ssubset sub ⟨e,removed_self ha he⟩)
    have h := Nat.mul_le_mul (show (S \ N.removed u α S e).card + 1 ≤ S.card from lt)
      (show (S \ N.removed u α S e).card + 1 ≤ S.card from lt)
    nlinarith [Nat.mul_le_mul_right S.card lt]

theorem Delete.far (d : N.Delete u α S J c) (ha : 0 ≤ α) :
    ∀ e ∈ J, ∀ f ∈ J, e ≠ f → ¬N.Route univ (u e) (u f) (α*N.w e + α*N.w f) := by
  induction d with
  | stop => simp
  | @step S J c e he hm tail ih =>
    have aux (f) (hf : f ∈ J) : ¬N.Route univ (u e) (u f) (α*N.w e + α*N.w f) := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp (tail.sub hf)
      exact fun h => h2 (mem_removed.mpr ⟨h1,h.weaken (by
        linarith [mul_le_mul_of_nonneg_left (hm _ h1) ha])⟩)
    intro i hI j hJ hne h
    rcases mem_insert.mp hI with rfl|hi <;> rcases mem_insert.mp hJ with rfl|hj
    · contradiction
    · exact aux _ hj h
    · exact aux _ hi (h.symm.weaken (add_comm _ _).le)
    exact ih _ hi _ hj hne h

theorem Delete.mass (d : N.Delete u α S J c) (ha : 0 ≤ α)
    (p : N.G.Walk s t) (hs : N.Short p) (x : Sym2 V → ℝ)
    (hstart : ∀ e ∈ S, N.Start p e (u e) (x e))
    (hsep : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → N.Separate x e f) :
    N.weight S ≤ (1+4*α)*N.weight J := by
  induction d with
  | stop => simp [weight]
  | @step S J c e he hm tail ih =>
    let R := N.removed u α S e
    let r := 2*α*N.w e
    have sub : R ⊆ S := fun _ hf => (mem_removed.mp hf).1
    have hne : e ∉ J := fun h => (mem_sdiff.mp (tail.sub h)).2 (removed_self ha he)
    have bound : N.weight R ≤ (1+4*α)*N.w e := by
      have hw := N.pos e
      have hr : 0 ≤ r := by unfold r; positivity
      apply (interval_bound x N.w R N.pos (fun i hi j hj => hsep i (sub hi) j (sub hj))
        (x e-r) (x e+r+N.w e) (by linarith) ?_).trans (le_of_eq (by unfold r;ring))
      intro f hf
      have h := (hstart _ he).near (hstart _ (sub hf)) hs (mem_removed.mp hf).2
      exact ⟨h.1,add_le_add h.2 (hm _ (sub hf))⟩
    have hh := ih (fun f hf => hstart f (sdiff_subset hf))
      (fun i hi j hj => hsep i (sdiff_subset hi) j (sdiff_subset hj))
    have heq : N.weight (S \ R) + N.weight R = N.weight S := sum_sdiff sub
    rw [← heq,show N.weight (insert e J) = N.w e + N.weight J from sum_insert hne,mul_add,add_comm]
    exact add_le_add bound hh
end LocalError.Network
