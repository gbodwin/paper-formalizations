import IdDistance
namespace LightEFTSpanners.NativeWeighted.Layers.Rows
open Finset Raw Raw.Binary RationalDistance CorrectedRuntime
open scoped NNReal
variable {n m b : ℕ}
variable {d : Rows n m} {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {A S : Ids m}
variable {t : ℝ≥0} {r : ℚ}

def testId (d : Rows n m) (r : ℚ) (b : ℕ) (S : Ids m) (e : Fin m) : Bool × ℕ :=
  let W := width n b
  let p := times W (encode r) (encode (d.cost e))
  let z := short W (matrix (d.skeleton S) (d.cheapest S)) (d.x e) (d.y e) p.1
  (z.1, z.2 + charged W p.2)

theorem testId_spec (hd : Represents d G w A b) (hs : S ⊆ A) {e : Fin m} (he : e ∈ A)
    (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ)) :
    ((d.testId r b S e).1 = true ↔ NativeCovered G w t 0 S e) ∧
    (d.testId r b S e).2 ≤ (distanceBudget n+1)*arithmeticFee (width n b) := by
  have hw : b ≤ width n b := by unfold width;omega
  obtain ⟨hp,hc⟩ := times_spec (hr.widen hw) ((hd.bits e he).widen hw)
  obtain ⟨hq,hwq⟩ := short_spec (d.skeleton S) (d.cheapest S)
    (fun k => (price_ok hd hs k).1) (d.x e) (d.y e) (r*d.cost e)
  unfold testId
  dsimp only
  rw [hp,hq,hwq,add_mul,one_mul,shortTest_iff _ _ (fun k => (price_ok hd hs k).2),
    Rat.cast_mul,ht,hd.weight e he]
  refine ⟨⟨?_,?_⟩,add_le_add le_rfl hc⟩
  · rintro ⟨p,hp'⟩ F _ hF u v l
    have l' := hd.link e he
    obtain ⟨s,hweight⟩ := lift_walk hd hs p l'.left_mem l'.right_mem
    have hle : s.weight w ≤ t*w e := by
      exact_mod_cast (hweight.trans_le hp')
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)]
    rcases l'.eq_and_eq_or_eq_and_eq l with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [show u = ⟨d.x e,l'.left_mem⟩ from Subtype.ext hx.symm,
        show v = ⟨d.y e,l'.right_mem⟩ from Subtype.ext hy.symm]
      exact ⟨s,hle⟩
    · rw [show u = ⟨d.y e,l'.right_mem⟩ from Subtype.ext hy.symm,
        show v = ⟨d.x e,l'.left_mem⟩ from Subtype.ext hx.symm]
      exact ⟨s.reverse,by simpa using hle⟩
  · intro h
    have l := hd.link e he
    obtain ⟨p,hp'⟩ := h ∅ (empty_subset _) (by simp) ⟨_,l.left_mem⟩ ⟨_,l.right_mem⟩ l
    obtain ⟨s,hle⟩ := project_walk hd hs p
    exact ⟨s,hle.trans (by exact_mod_cast hp')⟩

/-- One tail-first pass. The current set is evaluated once per recursive step. -/
def pass (d : Rows n m) (r : ℚ) (b : ℕ) (seed : Ids m) : List (Fin m) → Ids m × ℕ :=
  List.rec (seed,0) (fun e _ z =>
    let h := d.testId r b z.1 e
    (if e ∈ z.1 ∨ h.1 = true then z.1 else insert e z.1,z.2+h.2))

theorem pass_cons (d : Rows n m) (r : ℚ) (b : ℕ) (S : Ids m) (e : Fin m) (es : List (Fin m)) :
    d.pass r b S (e::es) =
    let z := d.pass r b S es
    let h := d.testId r b z.1 e
    (if e ∈ z.1 ∨ h.1 = true then z.1 else insert e z.1,z.2+h.2) := rfl

theorem pass_spec (hd : Represents d G w A b) (hs : S ⊆ A) (hr : Fits b r)
    (ht : (r:ℝ) = (t:ℝ)) (es : List (Fin m)) (he : ∀ e ∈ es, e ∈ A) :
    (d.pass r b S es).1 = nativeGreedy G w t 0 S es ∧
    (d.pass r b S es).2 ≤ es.length*((distanceBudget n+1)*arithmeticFee (width n b)) := by
  induction es with
  | nil => simp [pass,nativeGreedy]
  | cons e es ih =>
    have hmem : ∀ a ∈ es, a ∈ A := fun a ha => he a (List.mem_cons_of_mem _ ha)
    obtain ⟨hz,hc⟩ := ih hmem
    have hsub : (d.pass r b S es).1 ⊆ A := by
      rw [hz]
      exact (nativeGreedy_subset_input _ _ _ _ _ _).trans
        (union_subset hs (fun a ha => hmem a (List.mem_toFinset.mp ha)))
    obtain ⟨hiff,hcost⟩ := testId_spec hd hsub (he e List.mem_cons_self) hr ht
    constructor
    · rw [hz] at hiff
      rw [pass_cons,nativeGreedy]
      dsimp only
      split_ifs <;> simp_all only [not_true_eq_false]
    · rw [List.length_cons,add_mul,one_mul]
      exact add_le_add hc hcost

end LightEFTSpanners.NativeWeighted.Layers.Rows
