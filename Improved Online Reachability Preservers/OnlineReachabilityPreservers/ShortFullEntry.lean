import OnlineReachabilityPreservers.ShortFullRoute

/-! Compare two records with a common first block and last label.
Only the return of the record landing later on the last label is needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

structure Entry (rows : Fin p → List (Fin n)) (W h : ℕ)
    (i j c : Fin p) (y z : Fin n) (B : Finset (Fin p)) : Prop where
  first : y ∈ rows i
  step : Before rows j y z
  last : z ∈ rows c
  left : Single rows i j y
  right : Single rows j c z
  other : c ≠ i
  few : B.card ≤ h
  clear : c ∉ B
  back : ∃ x t a, Back rows W h i j y x t a ∧ B = a.toFinset

variable {b : Fin p} {u v : Fin n} {B C : Finset (Fin p)}

theorem Entry.same (s : Entry rows W h i j c y z B)
    (r : Entry rows W h i j c u v C) : y = u ∧ z = v :=
  ⟨r.left.2 s.first s.step.1, r.right.2 s.step.2.1 s.last⟩

theorem Entry.cover (free : BridgeFree (Before rows) (h+5))
    (s : Entry rows W h i j c y z B) (r : Entry rows W h i b c u v C)
    (eq : block rows W i y = block rows W i u)
    (le : (rows c).idxOf z ≤ (rows c).idxOf v) : j ∈ insert b C := by
  by_contra bad
  obtain ⟨jb,away⟩ := not_or.mp (mt mem_insert.mpr bad)
  obtain ⟨w,t,a,rev,rfl⟩ := r.back
  have arc := rev.start _ r.step
  have before : Before rows i w y := by
    have lt := rev.earlier
    rw [← eq] at lt
    exact ⟨rev.onRow,s.first,lt_of_not_ge fun p => lt.not_ge (Nat.div_le_div_right p)⟩
  have go := rev.route.append (.cons before (Route.single s.step))
  have ia := rev.avoids.1
  have ba := rev.avoids.2
  have ja : j ∉ a := fun m => away (List.mem_toFinset.mpr m)
  have ca : c ∉ a := fun m => r.clear (List.mem_toFinset.mpr m)
  have ij := s.left.1
  have ib := r.left.1
  have jc := s.right.1
  have bc := r.right.1
  have ci := r.other
  have clean : (a ++ [i,j]).Nodup := by
    rw [List.nodup_append]
    exact ⟨rev.clean,by simp [ij],by simpa [List.disjoint_iff_ne] using
      (show ∀ e ∈ a, e ≠ i ∧ e ≠ j from fun _ m =>
        ⟨fun f => ia (f ▸ m),fun f => ja (f ▸ m)⟩)⟩
  have size := rev.length
  rcases le.eq_or_lt with e|e
  · obtain rfl := (List.idxOf_inj s.last).mp e
    exact go.forbidden clean (by simp [ba,Ne.symm ib,Ne.symm jb]) arc
      (by simp;omega) free
  have last : Before rows c z v := ⟨s.last,r.last,e⟩
  have fresh : c ∉ a ++ [i,j] := by simp [ca,ci,Ne.symm jc]
  exact (go.append (.single last)).forbidden
    (List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,clean⟩))
    (by simp [ba,Ne.symm ib,Ne.symm jb,bc]) arc (by simp;omega) free

end OnlineReachabilityPreservers.ShortFull
