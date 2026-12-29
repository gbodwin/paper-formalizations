import Spanning.LevelFinal

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

noncomputable def edgeLog (h : Trace n) (u : Requests n) :=
  joinsAll p h ++ (finals p h u).map fun e => key e.1 e.2.2

noncomputable def pairLog (h : Trace n) (u : Requests n) :=
  (finals p h u).map fun e => (e.1,e.2.1)

theorem edges_exact (u : Requests n) :
    (edgeLog p (trace p p.rounds).val u).toFinset = saved p := by
  ext e
  rw [List.mem_toFinset,edgeLog,List.mem_append,joins_all,List.mem_map]
  constructor
  · rintro (⟨v,w,rfl,j⟩|⟨⟨v,c,w⟩,m,rfl⟩)
    · exact recorded_key p (.inl j)
    · exact recorded_key p (.inr ⟨c,(final_iff p u _ _ _).mp m⟩)
  · intro he
    obtain ⟨_,v,w,rfl,r⟩ := mem_filter.mp he
    rcases r with j|⟨c,q⟩
    · exact .inl ⟨v,w,rfl,j⟩
    · exact .inr ⟨(v,c,w),(final_iff ..).mpr q,rfl⟩

theorem pairs_exact (u : Requests n) :
    (pairLog p (trace p p.rounds).val u).toFinset = pairs p := by
  ext ⟨v,c⟩
  rw [List.mem_toFinset,pairLog,List.mem_map,pairs,mem_filter]
  constructor
  · rintro ⟨⟨y,d,w⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨mem_univ _,by dsimp only; rw [(final_iff ..).mp h]; rfl⟩
  · rintro ⟨_,q⟩
    dsimp only at q
    cases h : witness p v c with
    | none => simp [h] at q
    | some w => exact ⟨(v,c,w),(final_iff ..).mpr h,rfl⟩

theorem length_flat {X Y : Type} [DecidableEq X] (f : X → List Y) (g : X → ℕ)
    (h : ∀ x, (f x).length ≤ g x) (xs : List X) (nd : xs.Nodup) :
    (xs.flatMap f).length ≤ ∑ x ∈ xs.toFinset, g x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.length_append,List.toFinset_cons,sum_insert (by simpa using no)]
    exact Nat.add_le_add (h y) (ih d)

theorem lengths (u : Requests n) (h : Trace n) :
    (edgeLog p h u).length ≤ p.rounds*n+reads p p.rounds ∧
    (pairLog p h u).length ≤ reads p p.rounds := by
  have a : (joinsAll p h).length ≤ p.rounds*n := by
    apply le_trans (length_flat _ (fun _ => 1) (fun z => joining_length p z.1 _ z.2)
      _ (nodup_toList (page p)))
    simp [page_count]
  have b : (finals p h u).length ≤ reads p p.rounds := by
    apply le_trans (length_flat _ _ (put_length p h u) _ (nodup_toList (page p)))
    rw [toList_toFinset]
    exact (area_eq p).le
  simp only [edgeLog,pairLog,List.length_append,List.length_map]
  exact ⟨Nat.add_le_add a b,b⟩

end Spanning.Levels
