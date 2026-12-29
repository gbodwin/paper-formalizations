import Weak.Routes
noncomputable section
namespace Directed.Grid
open Finset Adaptive
open scoped Classical
variable {L : ℕ} [NeZero L]

theorem far_coord (r c : Node L → ℕ) (start stop : Node L)
    (hi : ∀ x, r x ≤ L) (st : r start+c start=0) (en : r stop=L)
    (ed : ∀ x y, arc x y → r y ≤ r x + c x) :
    Far arc (fun x => (c x:ℝ)/L) start stop := by
  have pos := NeZero.pos L
  have lt : 0 < (L:ℝ) := Nat.cast_pos.mpr pos
  apply Potential.label_far (d:=fun x => (r x:ℝ)/L) _ (fun _ => by positivity)
  refine ⟨fun _ => by positivity,fun x => (div_le_one lt).mpr (by exact_mod_cast hi x),
    fun x y e => ?_,fun y e => ?_,(one_le_div lt).mpr (by exact_mod_cast en.ge),?_⟩
  · rw [← add_div]; gcongr; exact_mod_cast ed x y e
  · rw [show r y=0 by have := ed _ _ e; omega]; simp
  intro h; subst stop; omega

theorem ha (x : Node L) : a x ≤ L := by
  rcases x with i|⟨⟨i,j⟩⟩|w
  · cases i <;> simp [a]
  · simp [a]; split <;> omega
  cases w <;> simp [a]

omit [NeZero L] in
theorem hb (x : Node L) : b x ≤ L := by
  rcases x with i|⟨⟨i,j⟩⟩|w
  · cases i <;> simp [b]
  · exact j.isLt.le
  cases w <;> simp [b]

def special (x : Node L) : ℝ := db x / (L:ℝ)
def common (x : Node L) : ℝ := da x / (L:ℝ)
theorem sf : Far arc special (key L).1 (key L).2 :=
  far_coord b db _ _ hb rfl rfl (fun _ _ e => e.2.2.2)

theorem cf {x y : Node L} (hx : a x + da x = 0) (hy : a y=L) :
    Far arc common x y :=
  far_coord a da _ _ ha hx hy (fun _ _ e => e.2.2.1)

theorem demand {x y : Node L} (w : Node L → ℝ)
    (f : Far arc w x y) (h : ∀ v, w v ≤ 1/L) : (x,y) ∈ pairs L := by
  have pos := NeZero.pos L
  refine mem_filter.mpr ⟨mem_univ _,(Program.metric_far (fun _ => by positivity)).mpr ?_⟩
  intro S c
  exact (f S c).trans (sum_le_sum (fun i _ => h i))

theorem limits (x : Node L) : 0 ≤ common x ∧ common x ≤ 1/L ∧
    0 ≤ special x ∧ special x ≤ 1/L := by
  have dlo : da x ≤ 1 ∧ db x ≤ 1 := by
    rcases x with i|⟨⟨i,j⟩⟩|w <;> simp [da,db]
    split <;> omega
  exact ⟨by unfold common; positivity,div_le_div_of_nonneg_right (by exact_mod_cast dlo.1)
    (by positivity),by unfold special; positivity,
    div_le_div_of_nonneg_right (by exact_mod_cast dlo.2) (by positivity)⟩

theorem kmem : key L ∈ pairs L := demand _ sf (fun i => (limits i).2.2.2)
theorem hmem (i j : Block L) : heavy i j ∈ pairs L :=
  demand _ (cf (x:=left (some i)) (y:=right (some j)) rfl rfl) (fun x => (limits x).2.1)

theorem bills : (∑ x : Node L, common x) = 1 ∧ (∑ x : Node L, special x) = L := by
  have pos : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,common,special,da,db,
    nsmul_eq_mul,ite_div,pos]

theorem low (w : Node L → ℝ) (nn : ∀ x, 0 ≤ w x) (hf : Far arc w (key L).1 (key L).2) :
    L ≤ ∑ x, w x := by
  let f (p : Fin L × Fin L) := cell p.1 p.2
  have inj : Function.Injective f := by rintro ⟨i,j⟩ ⟨r,s⟩; simp [f,cell]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f)) (fun i _ _ => nn i))
  rw [sum_image inj.injOn,Fintype.sum_prod_type]
  have c (i : Fin L) : 1 ≤ ∑ j : Fin L, w (f (i,j)) := by
    have q := hf _ (packed i)
    rw [sum_image (show Function.Injective (cell i) by intro j k; simp [cell]).injOn] at q
    exact q
  simpa using (sum_le_sum (s:=univ) fun i _ => c i)
end Directed.Grid
