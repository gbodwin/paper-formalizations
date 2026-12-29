import Spanning.SolidCycle
import Spanning.SolidPool

namespace Spanning.Lower.Exposure.Connected
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {h s k l : ℕ}
    {a b : PortPair V s}

omit [DecidableEq V] in
theorem half (e : V ≃ Bool × Fin h) (c : Bool) :
    (univ.filter fun v => (e v).1 = c).card = h := by
  refine Eq.trans (b := (univ : Finset (Fin h)).card) ?_ (by simp)
  apply card_bij' (fun v _ => (e v).2) (fun i _ => e.symm (c,i))
  · intros; exact mem_univ _
  · intro i _
    simp
  · intro v hv
    rw [← (mem_filter.mp hv).2,Prod.eta,e.symm_apply_apply]
  · intro i _
    simp

theorem law_live (sz : Fintype.card V = 2*h) (odd : h = 2*l+1)
    (sq : s*s = 2*k+1) (kp : 0 < k) (diff : a.1 ≠ b.1) (i : Bool) :
    (law a b h i).Nonempty := by
  obtain ⟨e,separate⟩ := split_vertices sz diff
  let U := univ.filter fun v => (e v).1 = (e a.1).1
  let W := univ \ U
  have ua : a.1 ∈ U := by simp [U]
  have ub : b.1 ∈ W := by simp [W,U,Ne.symm separate]
  have cu : U.card = 2*l+1 := (half e _).trans odd
  have cw : W.card = 2*l+1 := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _),card_univ,sz,cu];omega
  obtain ⟨f,fa,inv,ne,mono⟩ := pair_sides U W ua ub (by simp [W]) cu cw
  have slots (v : V) := code_at sq (if v = a.1 then a.2 else b.2)
  choose E t using slots
  have ea : E a.1 a.2 = none := by simpa using t a.1
  have eb : E b.1 b.2 = none := by simpa [diff.symm] using t b.1
  let M := cyclic (spin e) f inv ne E
  have ab : M.mate a = b := by
    apply (coding E).injective
    change coding E ((coding E).symm (cycleMap (spin e) f (coding E a))) = coding E b
    rw [Equiv.apply_symm_apply]
    simp [coding,ea,eb,cycleMap,fa]
  have solid : M.Solid := by
    intro g fix x y
    have step (z : V) : g z = g (spin e z) := by
      have u := fix ((coding E).symm (z,some (false,⟨0,kp⟩)))
      simp only [M,cyclic,Equiv.apply_symm_apply,cycleMap] at u
      exact u
    have h1 := fix a
    rw [ab] at h1
    have same (z : V) : g z = g a.1 := by
      by_cases u : (e z).1 = (e a.1).1
      · exact equal_on_half e g step u
      have v : (e z).1 = (e b.1).1 := by
        have helper : ∀ x y z : Bool, x ≠ y → z ≠ x → z = y := by decide
        exact helper _ _ _ separate u
      exact (equal_on_half e g step v).trans h1.symm
    exact (same x).trans (same y).symm
  have fit (c : V → Bool) : Fits {(a,b)} (⟨c,M⟩ : World V s) := by
    intro u m
    obtain rfl := mem_singleton.mp m
    exact ab
  cases i
  · refine ⟨⟨fun _ => true,M⟩,in_solid.mpr ⟨(in_cloud _ _ _).mpr
      ⟨⟨fun _ => rfl,fun _ _ _ => rfl,?_⟩,fit _⟩,solid⟩⟩
    intro v
    simp [sz];omega
  · refine ⟨⟨fun z => (e z).1,M⟩,in_solid.mpr ⟨(in_cloud _ _ _).mpr
      ⟨⟨separate,?_,fun v => (half e (e v).1).ge⟩,fit _⟩,solid⟩⟩
    intro z za zb
    change (e z.1).1 = (e (M.mate z).1).1
    have val : (M.mate z).1 = (cycleMap (spin e) f (coding E z)).1 := rfl
    rw [val]
    change (e z.1).1 = (e (cycleMap (spin e) f (z.1,E z.1 z.2)).1).1
    rcases d : E z.1 z.2 with _|⟨_|_,u⟩
    · have other (w : PortPair V s) (ew : E w.1 w.2 = none) (n : z ≠ w) : z.1 ≠ w.1 := by
        intro eq
        apply n
        refine Prod.ext eq ((E z.1).injective ?_)
        rw [d,eq,ew]
      have v := mono z.1 (other a ea za) (other b eb zb)
      simp only [U,mem_filter,mem_univ,true_and] at v
      change (e z.1).1 = (e (f z.1)).1
      revert v
      generalize (e z.1).1 = x
      generalize (e (f z.1)).1 = y
      generalize (e a.1).1 = c
      cases x <;> cases y <;> cases c <;> decide
    · exact (congrArg Prod.fst (spin_step e z.1)).symm
    · have u' := congrArg Prod.fst (spin_step e ((spin e).symm z.1))
      rw [Equiv.apply_symm_apply] at u'
      exact u'

end Spanning.Lower.Exposure.Connected
