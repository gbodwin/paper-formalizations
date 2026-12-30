import Failure
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {T W : ℕ}

def part (l : ℕ) (f : S T → J T → Fin l → V T W × V T W) : Edges (V T W) :=
  (univ : Finset (Lane T × Fin l)).image (fun x => f x.1.1 x.1.2 x.2)

theorem part_size {l : ℕ} (h : l ≤ L T+1) (f : S T → J T → Fin l → V T W × V T W) :
    (part l f).card ≤ Fintype.card (Core T) := by
  apply le_trans card_image_le
  simp only [card_univ,Core,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ h

theorem inside_part {l : ℕ} (f : S T → J T → Fin l → V T W × V T W) (s : S T)
    (j : J T) (t : Fin l) : f s j t ∈ part l f :=
  mem_image.mpr ⟨((s,j),t),mem_univ _,rfl⟩

def skeleton (T : ℕ) (b : Fin W) : Edges (V T W) :=
  (part (L T) (fun s j t => (node s j t.val,node s j (t.val+1))) ∪
  part 1 (fun s j _ => (leaf (left s) b,node s j 0)) ∪
  part 1 (fun s j _ => (node s j (L T),leaf (right s.2 j) b)) ∪
  part (P T+1) (fun s j t => (node s j t.val,leaf (hub s.1 (.inl t)) b)) ∪
  part T (fun s j t => (node s j (P T+t.val+1),leaf (hub s.1 (.inr (j.1,t))) b))).filter
    (fun e => (G T W).adj e.1 e.2)

theorem size_skeleton (T : ℕ) (b : Fin W) :
    (skeleton T b).card ≤ 5*Fintype.card (V T W) := by
  unfold skeleton
  apply le_trans (card_filter_le _ _)
  have u (a c : Edges (V T W)) {k : ℕ} (ha : a.card ≤ k*Fintype.card (Core T))
      (hc : c.card ≤ Fintype.card (Core T)) :
      (a ∪ c).card ≤ (k+1)*Fintype.card (Core T) := by
    rw [Nat.succ_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ha hc)
  apply le_trans _ (Nat.mul_le_mul_left 5 (show Fintype.card (Core T) ≤ Fintype.card (V T W)
    by unfold V;rw [Fintype.card_sum];omega))
  apply u _ _ _ (part_size (by unfold L;omega) _)
  apply u _ _ _ (part_size (by unfold L;omega) _)
  apply u _ _ _ (part_size (by omega) _)
  apply u _ _ _ (part_size (by omega) _)
  rw [one_mul]
  exact part_size (by omega) _

def proxy (C : Finset (V T W)) (b : Fin W) : V T W → V T W
  | .inl x => .inl x
  | .inr (z,w) => leaf z (if leaf z w ∈ C then w else b)

def kept (C : Finset (V T W)) (b : Fin W) (x y : V T W) :=
  (G T W).adj x y ∧ (free (G T W) C x y ∨ arc (skeleton T b) x y)

theorem moved (C : Finset (V T W)) (b : Fin W) {x y : V T W} (l : Link x y) :
    kept C b (proxy C b x) (proxy C b y) := by
  cases l with
  | up s j t h =>
    refine ⟨Or.inl (.up s j t h), Or.inr (Or.inl (mem_filter.mpr ⟨?_,Or.inl (.up s j t h)⟩))⟩
    simp only [mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (inside_part _ s j ⟨t,h⟩))))
  | start s j w =>
    change kept C b (leaf (left s) (if leaf (left s) w ∈ C then w else b)) (node s j 0)
    split
    · rename_i h;exact ⟨Or.inl (.start s j w),Or.inl (Or.inl h)⟩
    · refine ⟨Or.inl (.start s j b),Or.inr (Or.inl (mem_filter.mpr ⟨?_,Or.inl (.start s j b)⟩))⟩
      simp only [mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr (inside_part _ s j 0))))
  | stop s j w =>
    change kept C b (node s j (L T)) (leaf (right s.2 j) (if leaf (right s.2 j) w ∈ C then w else b))
    split
    · rename_i h;exact ⟨Or.inl (.stop s j w),Or.inl (Or.inr (Or.inl h))⟩
    · refine ⟨Or.inl (.stop s j b),Or.inr (Or.inl (mem_filter.mpr ⟨?_,Or.inl (.stop s j b)⟩))⟩
      simp only [mem_union]
      exact Or.inl (Or.inl (Or.inr (inside_part _ s j 0)))
  | early s j t w =>
    change kept C b (node s j t.val) (leaf (hub s.1 (.inl t)) (if leaf (hub s.1 (.inl t)) w ∈ C then w else b))
    split
    · rename_i h;exact ⟨Or.inl (.early s j t w),Or.inl (Or.inr (Or.inl h))⟩
    · refine ⟨Or.inl (.early s j t b),Or.inr (Or.inl (mem_filter.mpr ⟨?_,Or.inl (.early s j t b)⟩))⟩
      simp only [mem_union]
      exact Or.inl (Or.inr (inside_part _ s j t))
  | late s j t w =>
    change kept C b (node s j (P T+t.val+1)) (leaf (hub s.1 (.inr (j.1,t))) (if leaf (hub s.1 (.inr (j.1,t))) w ∈ C then w else b))
    split
    · rename_i h;exact ⟨Or.inl (.late s j t w),Or.inl (Or.inr (Or.inl h))⟩
    · refine ⟨Or.inl (.late s j t b),Or.inr (Or.inl (mem_filter.mpr ⟨?_,Or.inl (.late s j t b)⟩))⟩
      simp only [mem_union]
      exact Or.inr (inside_part _ s j t)

theorem fixed (C : Finset (V T W)) (b : Fin W) {x : V T W} (h : x ∈ C) : proxy C b x = x := by
  rcases x with c|⟨z,w⟩
  · rfl
  change leaf z w ∈ C at h
  simp only [proxy,h,↓reduceIte];rfl

theorem lift_walk (C : Finset (V T W)) (b : Fin W) {x y : V T W} {n : ℕ}
    (hx : x ∈ C) (hy : y ∈ C) (w : Walk (G T W).adj x y n) : Walk (kept C b) x y n := by
  have a : Walk (kept C b) (proxy C b x) (proxy C b y) n := by
    apply w.map
    intro u v h
    rcases h with l|l
    · exact moved C b l
    obtain ⟨e,g⟩ := moved C b l
    refine ⟨e.symm,?_⟩
    rcases g with (g|g|g|g)|g
    · exact .inl (.inr (.inl g))
    · exact .inl (.inl g)
    · exact .inl (.inr (.inr (.inr g)))
    · exact .inl (.inr (.inr (.inl g)))
    · exact .inr g.symm
  rwa [fixed C b hx,fixed C b hy] at a

/-- In the relaxed grant model from the lower bound, no lane graph of positive
bundle width can re-establish that separation anywhere on the balanced curve. -/
theorem reweight (T : ℕ) (hw : 0 < W) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ E : Edges (V T W), (∀ a ∈ E, (G T W).adj a.1 a.2) ∧
      Works 0 (G T W) (fun _ _ => E) ∧
      expense q (q^3/q) (fun _ _ => E) ≤ 5*((Fintype.card (V T W):ℝ)*q^2/q^3) := by
  let b : Fin W := ⟨0,hw⟩
  refine ⟨skeleton T b,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · intro C B _ x hx y hy n w _
    exact ⟨n,lift_walk C b hx hy w.1,by omega⟩
  simp only [expense,ex,Promote.const]
  refine (Nat.cast_le.mpr (size_skeleton T b)).trans ?_
  push_cast
  field_simp
  exact mul_le_of_le_one_right (by positivity) hq'
end Lanes
end
