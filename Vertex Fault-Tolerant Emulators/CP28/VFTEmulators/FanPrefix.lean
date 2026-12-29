import VFTEmulators.FanJoint
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

theorem ultimate {e : Sym2 (N m p)} (h : e ∈ input J p) :
    e = last m p ∨ block J e < 8 := by
  induction e using Sym2.ind with
  | _ b c =>
    have g := (mem J _ _).mp h
    change s(b,c) = s(u,v) ∨ tag J b c < 8
    cases b <;> cases c <;> simp [tag] at g ⊢ <;> split <;> decide
theorem endOrder {e : Sym2 (N m p)} (h : e ∈ input J p) :
    rank J e ≤ rank J (last m p) := by
  rcases ultimate J h with rfl|z
  · exact le_rfl
  exact (sooner J z).le
theorem weightOrder {e g : Sym2 (N m p)} (h : e ∈ input J p) (hg : g ∈ input J p) (d : rank J e ≤ rank J g) :
    W J e ≤ W J g := by
  rcases ultimate J h with l|l
  · by_cases t : block J g = 8
    · simp [l,W,t,last,show block J s((u : N m p),v) = 8 from rfl]
    have h' := monotone J d
    rw [l] at h'
    change 8 ≤ _ at h'
    -- restricted to graph edges
    rcases ultimate J hg with rfl|q
    · rw [l]
    omega
  induction g using Sym2.ind with
  | _ i j =>
    unfold W;rw [ite_eq_right l.ne]
    exact cheap J i j ⟨simple J _ _ hg,hg⟩
def completes (q : Coin (N m p)) (e : Sym2 (N m p)) :=
  e ∈ legs q ∧ legs q ⊆ span J R ∧ ∀ a ∈ legs q, rank J a ≤ rank J e
theorem offered (q : Coin (N m p)) (e : Sym2 (N m p)) (h : e ∈ input J p) :
    legs q ⊆ prior J R e ↔ q ∈ potential J p ∧
    ∃! a, completes J R q a ∧ rank J a < rank J e := by
  constructor
  · intro sub
    have pos : q ∈ potential J p := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro f g
      obtain ⟨a,l⟩ := (prior_mem J R).mp (sub g)
      have u1 := ((rule J R _).mp a).1
      exact ⟨(mem_filter.mp u1).2,(ultimate J u1).resolve_left fun eq =>
        (l.trans_le (endOrder J h)).ne (congrArg _ eq)⟩
    have n : (legs q).Nonempty := by unfold legs;split <;> simp
    obtain ⟨d,g,k⟩ := exists_max_image _ (rank J) n
    refine ⟨pos,d,⟨⟨g,fun _ a => ((prior_mem J R).mp (sub a)).1,k⟩,
      ((prior_mem J R).mp (sub g)).2⟩,?_⟩
    exact fun _ b => unique J (le_antisymm (k _ b.1.1) (b.1.2.2 _ g))
  rintro ⟨_,d,⟨⟨_,a,b⟩,l⟩,_⟩ f g
  exact (prior_mem J R).mpr ⟨a g, (b _ g).trans_lt l⟩

end
end VFTEmulators.Gadget
