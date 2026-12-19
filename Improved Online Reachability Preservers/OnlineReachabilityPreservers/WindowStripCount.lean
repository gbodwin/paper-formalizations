import OnlineReachabilityPreservers.WindowStripBalance

/-! Each arm used by the river forces a main arc using that arm.
The two main arcs then require four different auxiliary labels. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip.Balance
open Finset
variable {I : Type*} {s : Finset I} {r : I} {cost : I → I → ℤ}
    {aux : I → Prop} {right : I → Bool}

private theorem count (a b c d i j : I)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hi : i ∈ s) (hj : j ∈ s)
    (aa : aux a) (ab : aux b) (ac : aux c) (ad : aux d)
    (ni : ¬ aux i) (nj : ¬ aux j) (ij : i ≠ j)
    (diff : right a ≠ right b) (left : right c ≠ right a) (opp : right d ≠ right b)
    (cb : c ≠ b) (da : d ≠ a) : 6 ≤ s.card := by
  classical
  have cd : c ≠ d := by
    rintro rfl
    cases u : right a <;> cases v : right b <;> cases w : right c <;> simp_all
  have sub : ({a,b,c,d,i,j} : Finset I) ⊆ s :=
    insert_subset ha (insert_subset hb (insert_subset hc
      (insert_subset hd (insert_subset hi (singleton_subset_iff.mpr hj)))))
  refine le_trans ?_ (card_le_card sub)
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
    card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals
    simp only [mem_insert,mem_singleton]
    grind

theorem six (h : Balance s r cost aux right) : 6 ≤ s.card := by
  obtain ⟨a,ra⟩ := h.covered h.main
  obtain ⟨b,rb,diff,pair⟩ := h.partner a r ra
  obtain ⟨i,hi,ai⟩ := h.witness ra
  obtain ⟨j,hj,bj⟩ := h.witness rb
  have ri : r ≠ i := fun eq => h.apart (eq ▸ hi : r ∈ s)
  have rj : r ≠ j := fun eq => h.apart (eq ▸ hj : r ∈ s)
  have ij : i ≠ j := by rintro rfl;exact ri (pair i ai bj)
  obtain ⟨c,ci,e,_⟩ := h.partner a i ai
  obtain ⟨d,dj,f,_⟩ := h.partner b j bj
  have cb : c ≠ b := by rintro rfl;exact ri (pair i ai ci)
  have da : d ≠ a := by rintro rfl;exact rj (pair j dj bj)
  exact count a b c d i j (h.paid hi ai) (h.paid hj bj) (h.paid hi ci)
    (h.paid hj dj) hi hj (h.roles _ _ ai).1 (h.roles _ _ bj).1
    (h.roles _ _ ci).1 (h.roles _ _ dj).1 (h.roles _ _ ai).2 (h.roles _ _ bj).2
    ij diff e.symm f.symm cb da

/-- The six labels are all on the chain. Counting the river as well,
the bridge would have size at least seven. -/
theorem bridge {V : Type*} {before : I → V → V → Prop} {k : ℕ} [DecidableEq I]
    (b : Bridge before k)
    (h : Balance (univ.image b.arc) b.river cost aux right) : 7 ≤ k+2 := by
  have ge := h.six
  rw [card_image_of_injective _ b.distinctArcs,card_univ,Fintype.card_fin] at ge
  omega

end OnlineReachabilityPreservers.WindowStrip.Balance
