import VFTEmulators.FanFirst
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

theorem firstHop {i j : N m p} (pos : 0 < tag J i j) (lt : tag J i j < 8)
    (F : Finset (N m p)) (sz : F.card ≤ 3) (ni : i ∉ F) (nj : j ∉ F)
    (prev : ∀ l, 0 < tag J i l → tag J i l ≤ tag J i j → l = j ∨ l ∈ F)
    (clear : untouched R i ∨ (tag J i j < 6 ∧ free J R i)) :
    Force J R i j F := by
  apply isolated J R F sz ni nj pos lt
  · intro l h
    have g := old J R h
    exact (prev l g.1 g.2).resolve_left (fun eq => by
      subst l;exact (lt_irrefl _ ((prior_mem J R).mp h).2))
  intro q a h
  rcases clear with c|⟨small,c⟩
  · exact c q a
  exact c q a (fun e g => lt_of_le_of_lt (monotone J ((prior_mem J R).mp (h g)).2.le) small)

theorem Xarm (i : Fin m) (ok : untouched R (x i)) :
    Force J R (x i) u {w,r,t} := by
  apply firstHop J R (by simp [tag]) (by simp [tag]) _ (by simp) (by simp) (by simp) _ (.inl ok)
  intro l;cases l <;> simp [tag]
theorem Yarm (i : Fin m) (ok : untouched R (y i)) :
    Force J R (y i) v {z} := by
  apply firstHop J R (by simp [tag]) (by simp [tag]) _ (by simp) (by simp) (by simp) _ (.inl ok)
  intro l;cases l <;> simp [tag]; split <;> simp

theorem spokes (i : Fin m) (ok : free J R (x i)) :
    s(x i,r) ∈ span J R ∧ s(x i,t) ∈ span J R := by
  constructor
  · refine (accept J R _ _).mpr ⟨by simp [tag],{w},?_⟩
    apply firstHop J R (by simp [tag]) (by simp [tag]) _ (by simp) (by simp) (by simp) _
      (.inr ⟨by simp [tag],ok⟩)
    intro l;cases l <;> simp [tag]
  refine (accept J R _ _).mpr ⟨by simp [tag],{w,r},?_⟩
  apply firstHop J R (by simp [tag]) (by simp [tag]) _ (by simp) (by simp) (by simp) _
    (.inr ⟨by simp [tag],ok⟩)
  intro l;cases l <;> simp [tag]

theorem leg {e : Sym2 (N m p)} {i j : N m p} (g : s(i,j) ∈ span J R)
    (lt : tag J i j < block J e) (cheap : tag J i j < 8) :
    unitLeg (input J p) (H J R e) (costW J) i j := by
  have h := ((rule J R _).mp g).1
  have ne := simple J i j h
  exact ⟨⟨ne,h⟩,⟨ne,mem_union_left _ ((prior_mem J R).mpr ⟨g,sooner J lt⟩)⟩,by simp [costW,cheap.ne]⟩

theorem drop (i j : Fin m) (ok : free J R (x i)) (hit : s(x i,y j) ∈ H J R s(x i,u)) :
    s(x i,u) ∉ span J R := by
  have init := seed J R
  have all : ∀ l ∈ ({w,r,t} : Finset (N m p)), unitLeg (input J p) (H J R s(x i,u))
      (costW J) (x i) l ∧ unitLeg (input J p) (H J R s(x i,u)) (costW J) l u := by
    intro l h
    have a := init.1 l (by simp at h ⊢;tauto)
    simp only [mem_insert,mem_singleton] at h
    have g : s(x i,l) ∈ span J R := by
      rcases h with rfl|rfl|rfl
      · exact (init.2 i).1
      · exact (spokes J R i ok).1
      exact (spokes J R i ok).2
    exact ⟨leg J R g (by rcases h with rfl|rfl|rfl <;> simp [block,tag])
      (by rcases h with rfl|rfl|rfl <;> simp [tag]),
      leg J R a (by rcases h with rfl|rfl|rfl <;> simp [block,tag])
        (by rcases h with rfl|rfl|rfl <;> simp [tag])⟩
  have yes := suppress _ (by simp) all ⟨by simp,hit⟩
    (leg J R (init.2 j).2.2 (by change 2 < 7;decide) (by simp [tag]))
    (leg J R (init.1 z (by simp)) (by change 1 < 7;decide) (by simp [tag]))
    (by simp [costW,tag]) (by simp [costW,tag])
    ⟨by simp,(mem J _ _).mpr (by simp [tag])⟩ (by simp [costW,tag]) (by simp) (by simp)
  intro g
  obtain ⟨_,F,h⟩ := (accept J R _ _).mp g
  exact h.2.2.2.not_ge (yes F h.1 h.2.1 h.2.2.1)

end
end VFTEmulators.Gadget
