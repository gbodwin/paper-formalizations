import VFTEmulators.PriorityGraph
namespace VFTEmulators.Online.Priority
open Finset Node Job _root_.VFTEmulators.Online.Min
noncomputable section
variable {m d : ℕ} {c : Tape m d} {r : Job m}

theorem forcing (π : Order m) (tk : take c r) : demand c r (pick π r) := by
  by_cases te : r = test
  · subst r
    simp only [pick]
    split
    · exact force_min test tk
    exact ⟨by simp,by simp [ends],by simp [ends],by simpa [unitW,ends] using alt_far c⟩
  rcases pick_possible π r te with eq|⟨i,rfl,h,eq⟩
  · rw [eq]
    exact force_min r tk
  rw [eq]
  exact other h

theorem legal_order (π : Order m) (c : Tape m d) :
    (plan m).Legal (ledger π c) c 2 := by
  refine ⟨well m,fun r => ?_⟩
  rw [same_prefix]
  exact ⟨fun tk => forcing π tk,((legal c).2 r).2⟩

def actual (π : Order m) (c : Tape m d) :=
  (plan m).Legal (ledger π c) c 2 ∧
  (∀ r, (plan m).run c 2 (pick π) (time r) = (priorEdges c r,H c r)) ∧
  (∀ r, take c r → ∀ F, demand c r F → wins π (pick π r) F)

theorem realized (π : Order m) (c : Tape m d) : actual π c := by
  refine ⟨legal_order π c,?_,fun _ _ _ bad => ranked π bad⟩
  intro r
  have h := (plan m).run_eq (ledger π c) c 2 (legal_order π c) (time r)
  exact h.trans (Prod.ext rfl (same_prefix π c r))

theorem same_psi (c : Tape m d) {f g : Job m → Finset (Node m)}
    (hf : possible f) (hg : possible g) (te : f test = g test) (j : Job m) :
    (plan m).psi ⟨take c,f⟩ j = (plan m).psi ⟨take c,g⟩ j := by
  by_cases eq : f j = g j
  · have h : (Schedule.Trace.mk (take c) f).fault j =
        (Schedule.Trace.mk (take c) g).fault j := eq
    unfold Schedule.psi
    rw [h]
    rfl
  have ne : j ≠ test := fun h => eq (h.symm ▸ te)
  have nb : j ≠ bridge := by
    intro h
    rcases hf j ne with a1|⟨_,a1,_⟩ <;> rcases hg j ne with a2|⟨_,a2,_⟩ <;> grind
  rw [covers c hf ne nb,covers c hg ne nb]

theorem same_mass (c : Tape m d) {f g : Job m → Finset (Node m)}
    (hf : possible f) (hg : possible g) (te : f test = g test) (j : Job m) :
    (plan m).mass ⟨take c,f⟩ j = (plan m).mass ⟨take c,g⟩ j := by
  have h := funext (same_psi c hf hg te)
  unfold Schedule.mass Schedule.counter
  rw [h]
  rfl

theorem split_mass (π : Order m) (c : Tape m d) (j : Job m) :
    (plan m).mass (ledger π c) j =
      if π b < π t then (plan m).mass (trace c) j else 0 := by
  split
  · rename_i h
    exact same_mass c (pick_possible π) (g := prefer) (fun _ _ => .inl rfl)
      (by simp [pick,prefer,h]) j
  rename_i h
  have ha : possible (m := m) alternate := fun _ ne => .inl (by simp [alternate,ne])
  exact (same_mass c (pick_possible π) ha (by simp [pick,alternate,h]) j).trans (zero_mass c j)

theorem success_iff (π : Order m) (c : Tape m d) (A : ℕ) :
    (plan m).Good (ledger π c) A ↔
      ¬ π b < π t ∨ c ∈ goodTapes m d A := by
  classical
  by_cases lt : π b < π t
  · constructor
    · intro H
      refine .inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro j tk
      have h := H j tk
      rwa [split_mass,ite_eq_left lt] at h
    · intro H j tk
      rw [split_mass,ite_eq_left lt]
      exact (mem_filter.mp (H.resolve_left (not_not.mpr lt))).2 j tk
  · have h : (plan m).Good (ledger π c) A := by
      intro j _
      rw [split_mass,ite_eq_right lt]
      exact Nat.zero_le _
    exact iff_of_true h (.inl lt)

end
end VFTEmulators.Online.Priority
