import VFTEmulators.Priority
namespace VFTEmulators.Online.Priority
open Finset Node Job _root_.VFTEmulators.Online.Min
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {i : Fin m} {r : Job m} {c : Tape m d} {x : Node m}

theorem initial (hi : i.val = 0) (e : s(z,x) ∈ priorEdges c (twig i)) : x = u := by
  obtain ⟨j,_,lt,eq⟩ := prior_iff.mp e
  cases j <;> simp [ends,time,hi] at lt eq; grind

theorem other (hi : i.val = 0) : demand c (twig i) {u} := by
  refine ⟨by simp,by simp [ends],by simp [ends],?_⟩
  change 5 * unitW (leaf i) z < cost (G m) (H c (twig i)) unitW {u} (leaf i) z
  rw [show cost (G m) (H c (twig i)) unitW {u} (leaf i) z =
    cost (G m) (H c (twig i)) unitW {u} z (leaf i) from cost_swap _ _ (fun _ => 1) _ _ _]
  apply lt_of_lt_of_le (show (5 : ℝ≥0∞) * unitW (leaf i) z < ⊤ by norm_num [unitW])
  apply le_dist
  intro val path
  cases path with
  | @cons _ y _ price _ e tail =>
    rcases classify e.2 with h|⟨_,_,_,eq⟩
    · exact (tail.start (mem_singleton.mpr (initial hi h))).elim
    simp at eq

def possible (f : Job m → Finset (Node m)) : Prop :=
  ∀ j, j ≠ test → f j = prefer j ∨ ∃ i, j = twig i ∧ i.val = 0 ∧ f j = {u}

theorem pick_possible (π : Order m) : possible (pick π) := by
  intro j ne
  cases j <;> simp [pick,prefer] at ne ⊢
  grind

theorem covers (c : Tape m d) {f : Job m → Finset (Node m)}
    (ok : possible f) (ne : r ≠ test) (nb : r ≠ bridge) :
    ((plan m).psi ⟨take c,f⟩ r) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  rcases ok r ne with e|⟨i,rfl,hi,hf⟩
  · have h' : p ∈ (plan m).psi (altTrace c) r := by
      obtain ⟨all,diff,fr,fl,rest⟩ := mem_filter.mp h
      change p.1 ∉ f r at fr
      change p.2 ∉ f r at fl
      have eq : (altTrace c).fault r = f r := by simp [altTrace,alternate,ne,e]
      exact mem_filter.mpr ⟨all,diff,eq.symm ▸ fr,eq.symm ▸ fl,rest⟩
    exact nb (only_bridge h')
  obtain ⟨_,_,_,free,_,_,_,⟨_,mem⟩⟩ := mem_filter.mp h
  change p.2 ∉ f (twig i) at free
  rw [hf] at free
  exact free (mem_singleton.mpr (initial hi (c := c) mem))

theorem redundant (c : Tape m d) {f : Job m → Finset (Node m)}
    (ok : possible f) (ne : r ≠ test) (nb : r ≠ bridge) :
    (plan m).bonus ⟨take c,f⟩ c r ⊆ insert ((plan m).label r) (priorEdges c r) := by
  classical
  intro e he
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨all,⟨diff,fr,fl,⟨ax,mx⟩,⟨ay,my⟩⟩,_⟩ := mem_filter.mp h
  change s((ends r).1,x) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) at mx
  change s((ends r).2,y) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) at my
  by_cases ex : x = (ends r).2
  · exact ex.symm ▸ my
  by_cases ey : y = (ends r).1
  · rw [ey,show s(x,(ends r).1) = s((ends r).1,x) from Sym2.eq_swap]
    exact mx
  have left := (mem_insert.mp mx).resolve_left (by simp; grind)
  have right := (mem_insert.mp my).resolve_left (by simp; grind)
  have hp : (x,y) ∈ (plan m).psi ⟨take c,f⟩ r :=
    mem_filter.mpr ⟨all,diff,fr,fl,ex,ey,⟨ax,left⟩,⟨ay,right⟩⟩
  rw [covers c ok ne nb] at hp
  exact (notMem_empty _ hp).elim

theorem monotone (c : Tape m d) (r : Job m) {f g : Job m → Finset (Node m)}
    (hf : possible f) (hg : possible g) :
    (plan m).emulator ⟨take c,f⟩ c r ⊆ (plan m).emulator ⟨take c,g⟩ c r := by
  intro e he
  rcases mem_union.mp he with h|h
  · exact mem_union_left _ h
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  obtain ⟨tk,lt⟩ := ((plan m).past_iff (record c)).mp hj
  have te : j ≠ test := by
    intro eq
    subst j
    cases r <;> simp [plan,time] at lt <;> omega
  by_cases eq : j = bridge
  · have sameF (f : Job m → Finset (Node m)) (ok : possible f) : f j = prefer j := by
      rcases ok j te with h|⟨_,h,_⟩
      · exact h
      grind
    have E : (plan m).offered ⟨take c,f⟩ j = (plan m).offered ⟨take c,g⟩ j := by
      funext p
      have w : (Schedule.Trace.mk (take c) f).fault j =
          (Schedule.Trace.mk (take c) g).fault j := (sameF f hf).trans (sameF g hg).symm
      unfold Schedule.offered
      rw [w]
      rfl
    unfold Schedule.bonus at h
    rw [E] at h
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩)
  exact mem_union_left _ ((plan m).sp_mono (record c) lt tk (redundant c hf te eq h))

theorem same_prefix (π : Order m) (c : Tape m d) (r : Job m) :
    (plan m).emulator (ledger π c) c r = H c r := by
  have base : possible (m := m) prefer := fun _ _ => .inl rfl
  exact (Subset.antisymm (monotone c r (pick_possible π) base)
    (monotone c r base (pick_possible π))).trans (same c r)

end
end VFTEmulators.Online.Priority
