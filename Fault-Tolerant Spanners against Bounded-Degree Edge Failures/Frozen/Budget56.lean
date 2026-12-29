prelude
import Tapes56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}
variable {f β ell : Nat}
open Branch38

open Select49 ClusterLaw

theorem fullBudget (z : Scale N t (threshold N (loss N D) D) u x)
    (hn : 0<N) (pd : 0<D) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10) (ch : mode D β)
    (nd : input.Nodup) :
    let cfg := config z hn pd pf fn lw up
    let G := (splitGraph cfg input).2
    let cs := Grow53.concrete D u x G
    ∀ g : Draw (order cs.get),
    probesAll cfg (input.length+1) input +
      spent G (List.finRange cs.length) cs.get W (loss N D) (Prose51.span D u) (Pack55.measured cs) g
        ≤ splitBudget N + drawBudget N := by
  intro cfg G cs g
  have first := polynomial cfg nd hn rfl
  obtain ⟨q,pq,hq,r,pad,_⟩ := (Grow53.certified (Pack55.reduce z (goodLoss N D)) ch).1 G
  obtain ⟨_,le,_,pm⟩ := Pack55.calibrate pq hq r pad
  obtain ⟨pw,top,_⟩ := weight z (goodLoss N D) pf fn lw up
  exact Nat.add_le_add first (tapes pm (Nat.le_trans le (Nat.min_le_left _ _)) pw top g)
end Pure56
