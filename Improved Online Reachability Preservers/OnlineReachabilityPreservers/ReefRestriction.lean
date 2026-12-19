import OnlineReachabilityPreservers.ReefStable
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Restrict the paths themselves. The alternative bridges use only
retained incidences, so the stability test now holds on the whole output. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

variable {out : Family n p}

theorem transport (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i))
    (kept : S = pieceIncidences out univ) :
    good rows k q S e ⊆ good out k q (pieceIncidences out univ) e := by
  subst S
  intro f m
  obtain ⟨_,d,lim,b,on,use,left,right⟩ := mem_filter.mp m
  have step {i : Fin p} {x y : Fin n}
      (u : (i,x) ∈ pieceIncidences out univ) (v : (i,y) ∈ pieceIncidences out univ)
      (xy : Before rows i x y) : Before out i x y :=
    (listBefore_sublist_iff (paths:=rows) (cut:=out) (ss i) (sub i)
      (mem_pieceIncidences.mp u).2 (mem_pieceIncidences.mp v).2).mpr xy
  let c : Bridge (Before out) d :=
    ⟨b.vertex,b.arc,b.river,b.distinctVertices,b.distinctArcs,b.river_ne_arc,
     step on.1 on.2.1 b.riverStep,fun i => step (on.2.2 i).1 (on.2.2 i).2 (b.arcStep i)⟩
  exact mem_filter.mpr ⟨mem_univ _,d,lim,c,on,use,left,right⟩

def Closed (rows : Family n p) (k q : ℕ) := Stable rows k q (pieceIncidences rows univ)

theorem realize (ss : ∀ i, (rows i).Nodup) (sub : S ⊆ pieceIncidences rows univ)
    (st : Stable rows k q S) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (rows i)) ∧ pieceIncidences out univ = S ∧
      mass out = S.card ∧ Closed out k q := by
  let out := erasePieceIncidences rows (pieceIncidences rows univ \ S)
  have part (i) : (out i).Sublist (rows i) := erasePieceIncidences_sublist ..
  have eq : pieceIncidences out univ = S := by
    unfold out
    rw [pieceIncidences_erase,sdiff_sdiff_right_self]
    exact inter_eq_right.mpr sub
  have nd i := (part i).nodup (ss i)
  refine ⟨out,part,eq,?_,?_⟩
  · rw [← eq,pieceIncidences_card nd];rfl
  intro e h
  exact (st e (eq ▸ h)).trans_le (Nat.mul_le_mul_left _ (card_le_card (transport ss part eq.symm)))

end OnlineReachabilityPreservers.Comparison.Reef
