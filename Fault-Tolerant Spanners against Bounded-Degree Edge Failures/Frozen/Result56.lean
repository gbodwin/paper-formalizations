prelude
import Run56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}
variable {f β ell : Nat}
open Branch38

open Transfer54

theorem theorem14 (hn : 0<N) (pd : 0<D) (pf : 1≤f) (he : 0<ell) (ch : mode D β)
    (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2)
    (hi : ExactOrder.Improvement N s A ell) :
    risk (launch input hn pd (Nat.le_max_left 1 (dial D ell (L N))) pf)
      (Pack55.improved input f s (loss N D) D (D*L N) A ell) (N*N*2) (N^5) := by
  let j := dial D ell (L N)
  have stop := stopping hn he ch (ExactOrder.specialize hi)
  have convert {r b : Nat} {Y : Graph N} (bp : b^(max 1 j)≤N) (bound : r≤ell)
      (out : Rounding.result id input Y f r (N*f*b*Prose51.factor N (loss N D) D (D*L N))) :
      Pack55.improved input f s (loss N D) D (D*L N) A ell Y := by
    obtain ⟨c,hc,k⟩ := convert_price hn stop bp
    obtain ⟨ny,⟨sub,walk⟩,len⟩ := out
    refine ⟨c,hc,ny,⟨sub,?_⟩,Nat.le_trans len ?_⟩
    · intro F nf hk i a w p
      obtain ⟨l,z,e,h⟩ := walk F nf hk i a w p
      exact ⟨l,z,Nat.le_trans e (Nat.mul_le_mul_left _ bound),h⟩
    · rw [Nat.mul_assoc (N*f) c]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k)

  have bound : (if max 1 j=1 then 1 else Transfer54.stretch D (max 1 j)) ≤ ell := by
    split
    · exact he
    · rw [Nat.max_eq_right (by omega : 1≤j)]
      exact (maximal D ell (L N) he).2.1
  have law := theorem13 hn pd (Nat.le_max_left 1 j) pf ch nd loop
  have m := Duo47.map_risk (g:=id) (Q:=Pack55.improved input f s (loss N D) D (D*L N) A ell) law
    (fun _ a => by obtain ⟨_,bp,g⟩ := a;exact convert bp bound g)
  rw [List.map_id] at m
  exact m
end Pure56
