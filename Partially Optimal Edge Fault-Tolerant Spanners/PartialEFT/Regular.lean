import PartialEFT.Lower

namespace PartialEFT
open Finset Graph
open scoped ENNReal
variable {V E : Type} [LinearOrder E] {G : Graph V E} {D H : Finset E} {f r : ℕ}

/-- Isolate the left endpoint of each proposed missing edge.
The deleted faults need not include the missing edge itself. -/
theorem isolate (eft : G.EFT (fun _ => 1) D H f r)
    (degree : ∀ e ∈ D, ∃ S ⊆ D, S.card ≤ f+1 ∧
      ∀ d ∈ D, ∀ t, G.Link d (G.left e) t → d ∈ S) : H = D := by
  refine Subset.antisymm eft.1 ?_
  intro e he
  by_contra ne
  obtain ⟨S,ss,size,inc⟩ := degree e he
  have l : G.Link e (G.left e) (G.right e) := Or.inl ⟨rfl,rfl⟩
  let F := S.erase e
  have bound : F.card ≤ f := by
    unfold F
    rw [card_erase_of_mem (inc _ he _ l)]
    omega
  have b := eft.2 F ((erase_subset _ _).trans ss) bound (G.left e) (G.right e)
  have direct : G.dist (fun _ => 1) (D \ F) (G.left e) (G.right e) ≤ 1 :=
    edge l (mem_sdiff.mpr ⟨he,notMem_erase _ _⟩)
  have impossible : ∀ s t p, G.InGraph (H \ F) s t p → s = G.left e → t = G.right e → False := by
    rintro s t p ⟨w,m⟩ rfl rfl
    generalize h : G.left e = s at w
    generalize i : G.right e = t at w
    cases w with
    | nil => exact G.loopless e (h.trans i.symm)
    | @cons _ u _ d _ z _ =>
      obtain ⟨a,c⟩ := mem_sdiff.mp (m d (by simp))
      exact c (mem_erase.mpr ⟨fun eq => ne (eq ▸ a),inc d (eft.1 a) u (h.symm ▸ z)⟩)
  have top : (⊤ : ℝ≥0∞) ≤ G.dist (fun _ => 1) (H \ F) (G.left e) (G.right e) := by
    apply le_iInf
    exact fun p => (impossible _ _ _ p.2 rfl rfl).elim
  have bad : (⊤ : ℝ≥0∞) ≤ r := (top.trans b).trans (by
    simpa using mul_le_mul_of_nonneg_left direct (show (0 : ℝ≥0∞) ≤ r from bot_le))
  exact ENNReal.natCast_ne_top r (top_le_iff.mp bad)

def rectangle (a b : ℕ) : Incidence (Fin a) (Fin b) (Fin a × Fin b) where
  point := Prod.fst
  line := Prod.snd
  unique _ _ := Prod.ext

theorem linear_term {N f : ℕ} (hn : 2 ≤ N) (hf : f ≤ N) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
      (J : Graph V E), Fintype.card V = N ∧ ∀ r (H : Finset E),
        J.EFT (fun _ => 1) univ H f r → H = univ ∧ f*N ≤ 6*H.card := by
  let b := min f (N/2)
  let a := N-b
  let _ := weightOrder (fun _ : Fin a × Fin b => 1)
  refine ⟨Fin a ⊕ Fin b,Fin a × Fin b,inferInstance,inferInstance,inferInstance,(rectangle a b).graph,?_,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,a,b]
    omega
  intro r H eft
  have eq : H = univ := by
    apply isolate eft
    intro e _
    refine ⟨univ.image (fun i : Fin b => (e.1,i)),subset_univ _,
      card_image_le.trans (by simp [b]),?_⟩
    intro d _ t h
    rcases h with ⟨p,_⟩|⟨_,p⟩
    · have m : d.1 = e.1 := Sum.inl.inj p
      exact mem_image.mpr ⟨d.2,mem_univ _,by simp [← m]⟩
    · contradiction
  refine ⟨eq,?_⟩
  rw [eq,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have h : f ≤ 3*b := by unfold b; omega
  have k : N ≤ 2*a := by unfold a b; omega
  exact (Nat.mul_le_mul h k).trans (le_of_eq (by ring))

end PartialEFT
