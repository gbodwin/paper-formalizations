import PartialEFT.Greedy

namespace PartialEFT.Graph
open Finset
open scoped ENNReal
noncomputable section
variable {V E : Type} {G : Graph V E} {w : E → ℝ≥0∞}
  {H D F : Finset E} {s t : V} {p : List E} {e : E} {r f k : ℕ}

theorem dist_flip : G.dist w H s t ≤ G.dist w H t s := by
  apply le_iInf
  rintro ⟨p,i,j⟩
  simpa [cost,List.map_reverse] using route (w := w) (H := H)
    ⟨i.rev,fun d hd => j d (List.mem_reverse.mp hd)⟩

theorem follow (l : G.Link e s t) (a : ℝ≥0∞)
    (h : G.dist w H (G.left e) (G.right e) ≤ a) : G.dist w H s t ≤ a := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact dist_flip.trans h

variable [LinearOrder E]

def test₁ (G : Graph V E) (w : E → ℝ≥0∞) (f r : ℕ) (H : Finset E) (e : E) : Prop :=
  ∃ F ⊆ H, F.card ≤ f ∧ r * w e < G.dist w (H \ F) (G.left e) (G.right e)

theorem cheap (hw : Monotone w) (lt : ∀ d ∈ H, d < e)
    (i : G.InGraph (H \ F) (G.left e) (G.right e) p) (len : p.length ≤ r) :
    G.dist w (H \ F) (G.left e) (G.right e) ≤ r * w e :=
  (route i).trans ((cost_le (fun d hd => hw (lt d (mem_sdiff.mp (i.2 d hd)).1).le)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) bot_le))

theorem exact_spec (G : Graph V E) (hw : Monotone w) (f r : ℕ) :
    G.Spec w f r f (G.test₁ w f r) where
  yes H e lt yes := by
    obtain ⟨F,i,j,l⟩ := yes
    exact ⟨F,i,j,fun _ hp => lt_of_not_ge (fun len => l.not_ge (cheap hw lt hp len))⟩
  no H e _ no F hf s t l := by
    apply follow l
    by_contra! h
    apply no
    refine ⟨F ∩ H,inter_subset_right, (card_le_card inter_subset_left).trans hf, ?_⟩
    have z : H \ (F ∩ H) = H \ F := by ext; simp
    rwa [z]

/-- The modified scan looks for a short hop path, discards its edges,
and repeats. After f+1 successful finds the answer is NO. -/
def Short (G : Graph V E) (H : Finset E) (e : E) (r : ℕ) (p : List E) :=
  G.InGraph H (G.left e) (G.right e) p ∧ p.length ≤ r

open Classical in
def cutTest (G : Graph V E) (e : E) (r : ℕ) (H : Finset E) (f : ℕ) : Prop :=
  if h : ∃ p, G.Short H e r p then
    match f with
    | 0 => False
    | g+1 => cutTest G e r (H \ h.choose.toFinset) g
  else True

theorem cutTest_spec (G : Graph V E) (e : E) (r : ℕ) (H : Finset E) (f : ℕ) :
    (G.cutTest e r H f → ∃ F ⊆ H, F.card ≤ r*f ∧ G.Cut H e r F) ∧
    (¬G.cutTest e r H f → ∀ F : Finset E, F.card ≤ f →
      ∃ p, G.Short (H \ F) e r p) := by
  classical
  induction f generalizing H with
  | zero =>
    rw [cutTest]
    split
    · rename_i h
      refine ⟨False.elim,fun _ F hf => ?_⟩
      have z : F = ∅ := by simpa using hf
      simpa [z] using h
    · rename_i h
      exact ⟨fun _ => ⟨∅,empty_subset _,by simp,fun p hp =>
        lt_of_not_ge (fun len => h ⟨p,by simpa using hp,len⟩)⟩,fun n => (n trivial).elim⟩
  | succ f ih =>
    rw [cutTest]
    split
    · rename_i h
      let S := h.choose.toFinset
      have hs : S ⊆ H := fun _ hd => h.choose_spec.1.2 _ (List.mem_toFinset.mp hd)
      obtain ⟨yes,no⟩ := ih (H \ S)
      constructor
      · intro a
        obtain ⟨F,i,j,l⟩ := yes a
        refine ⟨F ∪ S,union_subset (i.trans sdiff_subset) hs,?_,?_⟩
        · have m : S.card ≤ r := (List.toFinset_card_le _).trans h.choose_spec.2
          rw [Nat.mul_succ]
          exact (card_union_le _ _).trans (Nat.add_le_add j m)
        · intro p hp
          apply l p
          refine ⟨hp.1, fun d hd => ?_⟩
          have := hp.2 d hd
          simp only [mem_sdiff,mem_union] at this ⊢
          tauto
      · intro a F hf
        by_cases hF : ∃ d ∈ F, d ∈ S
        · obtain ⟨d,i,j⟩ := hF
          obtain ⟨p,⟨w,m⟩,len⟩ := no a (F.erase d) (by rw [card_erase_of_mem i]; omega)
          refine ⟨p,⟨w,fun x hx => ?_⟩,len⟩
          have k := m x hx
          simp only [mem_sdiff,mem_erase] at k ⊢
          grind
        · refine ⟨h.choose,⟨h.choose_spec.1.1,fun d hd =>
            mem_sdiff.mpr ⟨h.choose_spec.1.2 _ hd,fun i =>
              hF ⟨d,i,List.mem_toFinset.mpr hd⟩⟩⟩,h.choose_spec.2⟩
    · rename_i h
      exact ⟨fun _ => ⟨∅,empty_subset _,by simp,fun p hp =>
        lt_of_not_ge (fun len => h ⟨p,by simpa using hp,len⟩)⟩,fun n => (n trivial).elim⟩

def test₂ (G : Graph V E) (f r : ℕ) (H : Finset E) (e : E) := G.cutTest e r H f

theorem modified_spec (G : Graph V E) (hw : Monotone w) (f r : ℕ) :
    G.Spec w f r (r*f) (G.test₂ f r) where
  yes H e _ := (G.cutTest_spec e r H f).1
  no H e lt a F hf s t l := by
    obtain ⟨p,i,j⟩ := (G.cutTest_spec e r H f).2 a F hf
    exact follow l _ (cheap hw lt i j)

theorem lemma31 (G : Graph V E) (hw : Monotone w) (f : ℕ) (hk : 0 < k) (D : Finset E) :
    let H := greedy (G.test₁ w f (2*k-1)) D
    G.EFT w D H f (2*k-1) ∧ ∃ B, G.Strong H B (2*k) ∧ B.card ≤ H.card*f := by
  simpa only [show 2*k-1+1 = 2*k by omega] using
    correctness (by omega : 0 < 2*k-1) (G.exact_spec hw f _) D

theorem lemma32 (G : Graph V E) (hw : Monotone w) (f : ℕ) (hk : 0 < k) (D : Finset E) :
    let H := greedy (G.test₂ f (2*k-1)) D
    G.EFT w D H f (2*k-1) ∧ ∃ B, G.Strong H B (2*k) ∧ B.card ≤ H.card*((2*k-1)*f) := by
  simpa only [show 2*k-1+1 = 2*k by omega] using
    correctness (by omega : 0 < 2*k-1) (G.modified_spec hw f _) D

end
end PartialEFT.Graph
