import VFTEmulators.RejectCover
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

inductive Place where
 | source | left | hit | right | sink
open Place

def height : Place → ℕ
 | source => 0
 | left => 1
 | hit => 4
 | right => 5
 | sink => 6
def level : Place → ℕ
 | source => 1
 | left => 0
 | sink => 2
 | hit | right => 3
def inputOK : Place → Place → Bool
 | source,left | source,sink | hit,sink | right,sink | hit,right | right,right => true
 | _,_ => false
def outOK : Place → Place → Bool
 | source,left | left,left | left,hit | hit,hit | hit,right | right,right | right,sink => true
 | _,_ => false

theorem baseStep : ∀ a b, (inputOK a b || inputOK b a) = true → level b ≤ level a + 1 :=
  by intro a b; cases a <;> cases b <;> decide
theorem topStep : ∀ a b, (outOK a b || outOK b a) = true →
    height b ≤ height a + 1 ∨ (level a = 0 ∧ height b ≤ height a + level b) :=
  by intro a b; cases a <;> cases b <;> decide

variable {G H : Graph V} {w : Weight V} {F : Finset V}
omit [DecidableEq V] in
theorem finalCut (mark : V → Place) (hu : mark u = source) (hv : mark v = sink)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b)
    (input : ∀ a b, a ∉ F → b ∉ F → Adj G a b →
      (inputOK (mark a) (mark b) || inputOK (mark b) (mark a)) = true)
    (out : ∀ a b, a ∉ F → b ∉ F → Adj H a b →
      (outOK (mark a) (mark b) || outOK (mark b) (mark a)) = true)
    (sz : F.card ≤ f) (nu : u ∉ F) (nv : v ∉ F) (wt : w u v * 16 = 17) :
    forces G H w f 5 u v F := by
  have lips (a b : V) (ha : a ∉ F) (hb : b ∉ F) (e : Adj G a b) :
      (level (mark b) : ℝ≥0∞) ≤ level (mark a) + w a b := by
    apply le_trans _ (add_le_add le_rfl (low _ _ e))
    exact_mod_cast baseStep _ _ (input _ _ ha hb e)
  have L (a b : V) (ha : a ∉ F) (hb : b ∉ F) (e : Adj H a b) :
      (height (mark b) : ℝ≥0∞) ≤ height (mark a) + dist G w F a b := by
    rcases topStep _ _ (out _ _ ha hb e) with h|⟨z1,n⟩
    · apply le_trans _ (add_le_add le_rfl (positive low e.1))
      exact_mod_cast h
    have r := Online.potential G w F (level ∘ mark) lips (x := a) (y := b) z1
    apply le_trans _ (add_le_add le_rfl r)
    simp only [Function.comp_apply]
    exact_mod_cast n
  have barrier : (6 : ℝ≥0∞) ≤ cost G H w F u v := by
    simpa [hv,height] using Online.potential H (dist G w F) F (height ∘ mark) L
      (x := u) (y := v) (by simp [hu,height])
  refine ⟨sz,nu,nv,lt_of_lt_of_le ?_ barrier⟩
  by_contra! bad
  have h := mul_le_mul' bad (le_refl (16 : ℝ≥0∞))
  rw [mul_assoc,wt] at h
  norm_num at h

end
end VFTEmulators.Reject
