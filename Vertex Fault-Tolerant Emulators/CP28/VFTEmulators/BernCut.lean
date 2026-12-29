import VFTEmulators.BernPolicy
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {s : Shape}
local notation "V" => Pt s

def cross (s : Shape) :=
  (side s false ×ˢ side s true).image fun p => s(p.1,p.2)
theorem sizeCross (s : Shape) : (cross s).card ≤ (s.t+1)^2 := by
  apply card_image_le.trans
  rw [card_product,sizeS,sizeS,pow_two]
theorem apart {x : V} (a : x ∈ side s false) (b : x ∈ side s true) : False := by
  rcases x with ⟨i,_|k⟩|p <;> simp [side,tails,leaf,core] at a b <;> grind
theorem offered (s : Shape) : cross s ⊆ coins (Pt s) := by
  intro e m
  obtain ⟨⟨i,j⟩,g,rfl⟩ := mem_image.mp m
  have ne : i ≠ j := by
    have k := mem_product.mp g
    exact fun eq => apart k.1 (eq.symm ▸ k.2)
  simpa [coins] using ne

theorem noKept {x y : V} (a : x ∈ side s false) (b : y ∈ side s true) :
    y ∉ kept x ∧ x ∉ kept y := by
  rcases x with ⟨i,_|k⟩|p <;> rcases y with ⟨j,_|l⟩|q <;>
    simp [side,tails,leaf,core] at a b <;> subst_vars <;>
    simp [kept,faults,tails,leaf,core,shared]
theorem noCross {x y : V} (a : x ∈ side s false) (b : y ∈ side s true) :
    s(x,y) ∉ scaffold kept := by
  intro m
  obtain ⟨i,_,g⟩ := mem_biUnion.mp m
  obtain ⟨j,n,e⟩ := mem_image.mp g
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exact (noKept a b).1 n
  exact (noKept a b).2 n

def active (x : V) := x ∈ side s false ∨ x ∈ side s true
theorem stays (x y : V) (_ : active x) (a : Adj (graph s) x y) (g : y ∉ faults s) :
    active y := by
  have m := (mem ..).mp a.2
  rcases y with ⟨i,_|j⟩|⟨k|p⟩
  · cases i <;> simp [active,side,core]
  · cases i <;> simp [active,side,tails,leaf]
  · simp [faults,shared] at g
  have e := (symm ..).mp m
  simp [actual,kept] at e
theorem trapped {x y : V} {A : Graph V} {a : ℝ≥0∞} (dis : Disjoint A (cross s))
    (path : Route (output kept A) (dist (graph s) unitW (faults s)) (faults s) x y a)
    (fin : a < ⊤) (left : x ∈ side s false) : y ∈ side s false := by
  induction path with
  | nil => exact left
  | @cons i j _ _ _ e _ ih =>
    obtain ⟨m,n⟩ := ENNReal.add_lt_top.mp fin
    obtain ⟨_,_,q⟩ := attained (fun _ _ _ => unit_nat) m
    apply ih n
    rcases reach_closed (C := active) (.inl left) q stays with a1|a1
    exact a1
    rcases mem_union.mp e.2 with b|b
    · exact (noCross left a1 b).elim
    exact (disjoint_left.mp dis b (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨left,a1⟩,rfl⟩)).elim

end
end VFTEmulators.Bern
