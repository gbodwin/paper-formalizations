import PublicGoods.CappedAssembly
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n : ℕ}

theorem root_le {rs : List (Row n)} {x : QV n} {z : ℚ} {i : Fin n}
    {y : RV n} (hy : y ∈ Box) (hz : Holds rs y z)
    (he : Function.update y i 0 = liftQ x) :
    (recover i rs x z : ℝ) ≤ y i := by
  have hm : recover i rs x z ∈ candidates i rs x z := List.max_mem _
  have h (t : ℚ) (ht : t ∈ candidates i rs x z) : (t : ℝ) ≤ y i := by
    simp only [candidates,List.mem_cons,List.mem_map,posRows,List.mem_filter,decide_eq_true_eq] at ht
    rcases ht with rfl | ⟨r,⟨hr,pr⟩,rfl⟩
    · simpa using hy.1 i
    rw [root,Rat.cast_div,Rat.cast_sub,Row.cast_eval,← he,Row.frozen_update,
      div_le_iff₀ (Rat.cast_pos.mpr pr)]
    have hh := (hz r hr).trans_eq (r.decompose y i)
    linarith only [hh]
  exact h _ hm

theorem minimal (ids : List (Fin n)) (rs : List (Row n)) (y : RV n)
    (hy : y ∈ Box) (hf : Free ids y) (hz : Holds rs y (solve ids rs).value)
    (hl : y ≤ liftQ (solve ids rs).point) : liftQ (solve ids rs).point ≤ y := by
  induction ids generalizing rs y with
  | nil =>
    intro i
    simpa [solve,liftQ] using hy.1 i
  | cons i ids ih =>
    let a := solve ids (cut i rs)
    rw [solve] at hz hl ⊢
    dsimp only at hl hz ⊢
    rw [lift_update] at hl ⊢
    have h0 : liftQ a.point ∈ Box := (solution ids (cut i rs)).1
    have hu : Function.update y i 0 ≤ liftQ a.point := by
      intro j
      by_cases e : j = i
      · simpa [e] using h0.1 i
      simpa [e,a] using hl j
    have hfree : Free ids (Function.update y i 0) := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      simp [e,hf j (by simp [e,hj])]
    have he := le_antisymm hu (ih _ _ (extend_point i hy hf le_rfl zero_le_one).1
      hfree (project i hy hz) hu)
    intro j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact root_le hy hz he
    rw [Function.update_of_ne e]
    exact (by simpa [e,a] using (congrFun he.symm j).le)

def zeroRow (n : ℕ) : Row n := ⟨0,0⟩
def feasibleRows (ids : List (Fin n)) (rs : List (Row n)) (x : RV n) :=
  x ∈ Box ∧ Free ids x ∧ Holds rs x 0

def bottom (ids : List (Fin n)) (rs : List (Row n)) :=
  (solve ids (zeroRow n :: rs)).point

theorem bottom_spec (ids : List (Fin n)) (rs : List (Row n))
    (hne : ∃ x, feasibleRows ids rs x)
    (hinf : ∀ x y, feasibleRows ids rs x → feasibleRows ids rs y → feasibleRows ids rs (x ⊓ y)) :
    feasibleRows ids rs (liftQ (bottom ids rs)) ∧
    ∀ y, feasibleRows ids rs y → liftQ (bottom ids rs) ≤ y := by
  obtain ⟨x,hx,hf,hr⟩ := hne
  let all := zeroRow n :: rs
  have he (t : RV n) : Holds all t 0 ↔ Holds rs t 0 := by
    simp [Holds,all,zeroRow,Row.eval]
  obtain ⟨ha,hs,_,hg,hu⟩ := solution ids all
  have hz : ((solve ids all).value : ℝ) = 0 := le_antisymm
    (by simpa [zeroRow,Row.eval] using hg (zeroRow n) (by simp [all]))
    (hu x hx hf 0 zero_le_one ((he _).mpr hr))
  rw [hz] at hg
  have hb : feasibleRows ids rs (liftQ (bottom ids rs)) := ⟨ha,hs,(he _).mp hg⟩
  refine ⟨hb,fun y hy => ?_⟩
  obtain ⟨ht,hs',hh⟩ := hinf _ _ hb hy
  exact (minimal ids all _ ht hs' (by rw [hz]; exact (he _).mpr hh) inf_le_left).trans inf_le_right
end PublicGoods.Exact
