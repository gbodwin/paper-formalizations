import Amplification.Pad
open SimpleGraph Finset
namespace Amplification.Threshold
open scoped Classical
noncomputable section
variable {N D b : ℕ}

def line (N : ℕ) : SimpleGraph (Fin N) := fromRel (fun x y => x.val+1 = y.val)

lemma line_upper (N : ℕ) : (line N).edgeFinset.card ≤ N := by
  let f (x : Fin N) := if h : x.val+1 < N then s(x,⟨x.val+1,h⟩) else s(x,x)
  have aux (x y : Fin N) (h : x.val+1 = y.val) : s(x,y) ∈ univ.image f := by
    refine mem_image.mpr ⟨x,mem_univ _,?_⟩
    have hl : x.val+1 < N := h.symm ▸ y.isLt
    simp only [f,hl,dite_true]
    rw [show (⟨x.val+1,hl⟩ : Fin N) = y from Fin.ext h]
  have sub : (line N).edgeFinset ⊆ univ.image f := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h : (line N).Adj x y := mem_edgeFinset.mp he
      rcases ((fromRel_adj ..).mp h).2 with he|he
      · exact aux _ _ he
      · rw [Sym2.eq_swap]; exact aux _ _ he
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

lemma line_reach (n : ℕ) (h : n < N) :
    (line N).Reachable ⟨0,by omega⟩ ⟨n,h⟩ := by
  induction n with
  | zero => exact ⟨.nil⟩
  | succ n ih =>
    have e : (line N).Adj ⟨n,by omega⟩ ⟨n+1,h⟩ := (fromRel_adj ..).mpr
      ⟨by intro he; have : n = n+1 := congrArg Fin.val he; omega,Or.inl rfl⟩
    exact (ih (by omega)).trans e.reachable

lemma line_walk {H : SimpleGraph (Fin N)} (sub : H ≤ line N)
    {x y : Fin N} (w : H.Walk x y) : y.val ≤ x.val + w.length := by
  induction w with
  | nil => simp
  | @cons a c z e p ih =>
    have step : a.val+1 = c.val ∨ c.val+1 = a.val := ((fromRel_adj ..).mp (sub e)).2
    rw [Walk.length_cons]
    omega

lemma line_forced (hn : D < N) {H : SimpleGraph (Fin N)} (h : LongSpans (line N) H D b) :
    N-1 ≤ H.edgeFinset.card := by
  let x : Fin N := ⟨0,by omega⟩
  let y : Fin N := ⟨N-1,by omega⟩
  have r : (line N).Reachable x y := line_reach _ _
  obtain ⟨p,hp⟩ := r.exists_walk_length_eq_edist
  have lo : N-1 ≤ 0 + p.length := line_walk le_rfl p
  have far : ↑D ≤ (line N).edist x y := by rw [← hp,ENat.natCast_le_natCast]; omega
  have hh := h.2 x y far
  rw [← hp,← Nat.cast_add] at hh
  have hr := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hh)
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  have bound : N-1 ≤ 0 + q.length := line_walk h.1 q
  have sub : q.edges.toFinset ⊆ H.edgeFinset := fun _ he =>
    mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup (q.isPath_of_length_eq_dist hq).isTrail.edges_nodup,
      Walk.length_edges] at size
  omega
end
end Amplification.Threshold
