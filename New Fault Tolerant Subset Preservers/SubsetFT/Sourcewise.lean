import SubsetFT.Dag
namespace SubsetFT.Intro
open Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]

/-- ICALP L84–85. The ordinary sourcewise preserver needs at most
one parent per source and vertex. Directions may be closed symmetrically. -/
theorem sourcewise {G : Rel n} {w : Cost n A} (nn : Nonnegative G w)
    (S : Hit.V n) (dir : Bool) (sym : dir = false → Symm G) :
    ∃ H, (dir = false → Symm H) ∧ AtMost dir H (S.length*n) ∧
      Preserves G H w (fun s _ => s ∈ S) (fun f => f = .ok) := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  let B := fun s (l : Edges n) => ∃ T, Out G T (refineCost w) s ∧ ∀ x y, T x y → (x,y) ∈ l
  have each : ∀ s, ∃ l : Edges n, l.length ≤ n ∧ B s l := by
    intro s
    obtain ⟨p,h⟩ := makeTree pos s
    refine ⟨(List.finRange n).map (fun x => (p x,x)),by simp,_,h,?_⟩
    rintro x y ⟨_,rfl⟩
    exact List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩
  obtain ⟨L,len,h⟩ := bundle S B n each
  let H : Rel n := fun u v => G u v ∧ ((u,v) ∈ L ∨ (dir = false ∧ (v,u) ∈ L))
  refine ⟨H,?_,⟨L,fun _ _ e => e.2,len⟩,Preserves.drop ?_⟩
  · intro e u v g
    refine ⟨sym e g.1,?_⟩
    exact g.2.elim (fun h => .inr ⟨e,h⟩) (fun h => .inl h.2)
  apply preserves_of_route (fun _ _ e => e.1)
  rintro f rfl s t hs b ⟨_,q,le⟩
  obtain ⟨_,sub,T,out,mem⟩ := h s hs
  have p := q.mono (cutSub G .ok)
  obtain ⟨_,best⟩ := shortest pos p
  exact ⟨_,(out.2 best).mono (fun _ _ a => ⟨⟨out.1 a,.inl (sub (mem _ _ a))⟩,trivial⟩),
    le_trans (best.2 p) le⟩
end SubsetFT.Intro
