import Spanning.SolidSwap
import Spanning.CloudRare

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s h d : ℕ}
    {H : Pins V s} {a b p r : PortPair V s} {A : Finset V}
    {w : World V s} {i : Bool}

open Classical in
noncomputable def solidSet (S : Finset (World V s)) :=
  S.filter fun w => w.M.Solid

omit [Fintype V] [DecidableEq V] in
theorem in_solid {S : Finset (World V s)} :
    w ∈ solidSet S ↔ w ∈ S ∧ w.M.Solid := by
  classical
  exact mem_filter

open Classical in
noncomputable def both (A : Finset V) (p : PortPair V s) (w : World V s) :=
  (options A p w).filter fun u => (w.M.mate u).1 ∉ A

theorem many_both (hw : w ∈ cloud H a b h i) (size : 2*d*A.card+2*A.card ≤ h) :
    2*d*(A.card*(s*s)) ≤ (both A p w).card := by
  let U := options A p w
  let T := U.filter fun u => (w.M.mate u).1 ∈ A
  have e : T.card ≤ A.card*(s*s) := by
    have bound : T.card ≤ (A ×ˢ (univ : Finset (Fin s × Fin s))).card :=
      card_le_card_of_injOn w.M.mate
        (fun _ m => mem_product.mpr ⟨(mem_filter.mp m).2,mem_univ _⟩) w.M.mate_inj.injOn
    simpa using bound
  have total : T.card + (both A p w).card = U.card :=
    card_filter_add_card_filter_not (fun u => (w.M.mate u).1 ∈ A)
  have t : (2*d+1)*(A.card*(s*s)) ≤ U.card :=
    many_options hw (by linarith)
  linarith

omit [DecidableEq V] in
theorem second_color (ab : (a,b) ∈ H) (cover : Covers H A)
    (hw : w ∈ cloud H a b h i) (fresh : r.1 ∉ A) :
    w.color (w.M.mate r).1 = w.color r.1 := by
  have guard : ¬ Locked H r := fun t => fresh (cover r t)
  exact (((in_cloud H a b).mp hw).1.2.1 r
    (fun e => guard ⟨_,ab,Or.inl e.symm⟩)
    (fun e => guard ⟨_,ab,Or.inr e.symm⟩)).symm

open Classical in
noncomputable def flipFlag (p : PortPair V s) (x : Move V s) :=
  decide ((x.1.M.swapReply p x.2).Solid)

noncomputable def chosen (p : PortPair V s) (x : Move V s) :=
  if flipFlag p x then x.2 else x.1.M.mate x.2

noncomputable def solidEncode (p : PortPair V s) (x : Move V s) :=
  (encode p ⟨x.1,chosen p x⟩,flipFlag p x)

def solidDecode (p : PortPair V s) (z : (World V s × PortPair V s) × Bool) : Move V s :=
  let y := decode p z.1
  ⟨y.1,if z.2 then y.2 else y.1.M.mate y.2⟩

omit [Fintype V] in
theorem solid_inverse {x : Move V s} (ne : p ≠ x.2) (far : p ≠ x.1.M.mate x.2) :
    solidDecode p (solidEncode p x) = x := by
  have n : p ≠ chosen p x := by unfold chosen;split <;> assumption
  have e := inverse (x := ⟨x.1,chosen p x⟩) (p := p) n
  simp only [solidDecode,solidEncode,e]
  unfold chosen
  cases f : flipFlag p x <;> simp [Matching.inv]

end Spanning.Lower.Exposure
