import LightEFTSpanners.PotentialForcing
import LightEFTSpanners.ConnectivityOptimum
import LightEFTSpanners.NativeExchangeConnectivity

/-! Formal interpretation of the assertion following Question 35.
Failed vertices are isolated so that surviving graphs use the same vertex type.
There are no surviving nonempty walks incident to a failed vertex. -/
namespace LightEFTSpanners.VertexLower
open SimpleGraph Finset LightSpanners
variable {V : Type*}
attribute [local instance] Classical.propDecidable

def surviving (G : SimpleGraph V) (F : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ F ∧ b ∉ F
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def VFT (G H : SimpleGraph V) (w : Sym2 V → ℝ) (t : ℝ) (f : ℕ) : Prop :=
  H ≤ G ∧ ∀ F : Finset V, F.card ≤ f → IsSpanner (surviving G F) (surviving H F) w t

def Preserves (G R : SimpleGraph V) (q : ℕ) : Prop :=
  R ≤ G ∧ ∀ F : Finset V, F.card ≤ q → ∀ u v,
    (surviving G F).Reachable u v ↔ (surviving R F).Reachable u v

def Optimal [Fintype V] (G R : SimpleGraph V) (w : Sym2 V → ℝ) (q : ℕ) : Prop :=
  Preserves G R q ∧ ∀ K : SimpleGraph V, Preserves G K q → totalWeight R w ≤ totalWeight K w

theorem optimum_exists [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (q : ℕ) :
    ∃ R, Optimal G R w q := by
  let S := {R : SimpleGraph V | Preserves G R q}
  have hn : S.Nonempty := ⟨G,le_rfl,by intros; rfl⟩
  obtain ⟨R,hR,hm⟩ := Set.exists_min_image S (fun K => totalWeight K w) (Set.toFinite S) hn
  exact ⟨R,hR,hm⟩

theorem optimal_pos [Fintype V] {G R : SimpleGraph V} {w : Sym2 V → ℝ} {q : ℕ}
    (hr : Optimal G R w q) (hw : ∀ e, 0 < w e) {x y : V} (he : G.Adj x y) :
    0 < totalWeight R w := by
  have h : (surviving G ∅).Adj x y := ⟨he,by simp,by simp⟩
  have hreach := (hr.1.2 ∅ (by simp) x y).mp h.reachable
  have hn : R.edgeFinset.Nonempty := by
    by_contra hem
    have hz := not_nonempty_iff_eq_empty.mp hem
    have hb : surviving R ∅ = ⊥ := by
      apply le_bot_iff.mp
      intro u v huv
      have hm := mem_edgeFinset.mpr ((mem_edgeSet R).mpr huv.1)
      simp [hz] at hm
    rw [hb] at hreach
    exact he.ne (by simpa using hreach)
  exact sum_pos (fun e _ => hw e) hn

abbrev Site (m f : ℕ) := Fin (2*m+2) × Fin f
variable {m f : ℕ}

def layer (x : Site m f) := x.1.val

def band (m f : ℕ) : SimpleGraph (Site m f) where
  Adj x y := x ≠ y ∧
    ((layer x ≤ layer y + 1 ∧ layer y ≤ layer x + 1) ∨
      (layer x = 0 ∧ layer y = 2*m+1) ∨ (layer y = 0 ∧ layer x = 2*m+1))
  symm := ⟨by intro x y h; exact ⟨h.1.symm,by have := h.2; omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def left (z : Fin f) (i : Fin m) : Site m f := (⟨2*i.val,by omega⟩,z)
def right (z : Fin f) (i : Fin m) : Site m f := (⟨2*i.val+2,by omega⟩,z)
def chord (z : Fin f) (i : Fin m) := s(left z i,right z i)
def input (m : ℕ) (z : Fin f) : SimpleGraph (Site m f) where
  Adj x y := (band m f).Adj x y ∨ ∃ i : Fin m, s(x,y) = chord z i
  symm := ⟨by
    intro x y h
    rcases h with h|⟨i,hi⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨i,(Sym2.eq_swap).trans hi⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with h|⟨i,hi⟩
    · exact h.ne rfl
    · rw [chord,Sym2.eq_iff] at hi
      have bad : left z i = right z i := by rcases hi with ⟨a,b⟩|⟨b,a⟩ <;> exact a.symm.trans b
      have := congrArg layer bad
      simp [layer,left,right] at this⟩

def cloud (f : ℕ) (i : Fin (2*m+2)) : Finset (Site m f) :=
  univ.image (fun j => (i,j))

@[simp] theorem cloud_card (i : Fin (2*m+2)) : (cloud f i).card = f := by
  rw [cloud,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

@[simp] theorem mem_cloud {i : Fin (2*m+2)} {x : Site m f} :
    x ∈ cloud f i ↔ x.1 = i := by simp [cloud,Prod.ext_iff,eq_comm]

theorem spare {F : Finset (Site m f)} (hf : F.card < 2*f) (i : Fin (2*m+2))
    (hi : cloud f i ⊆ F) (j : Fin (2*m+2)) (hne : j ≠ i) :
    ∃ x : Site m f, x ∉ F ∧ x.1 = j := by
  by_contra! h
  have hsub : cloud f j ⊆ F := by
    intro x hx; by_contra hh
    exact h x hh (mem_cloud.mp hx)
  have hd : Disjoint (cloud f i) (cloud f j) := by
    exact disjoint_left.mpr fun x hx hy => hne ((mem_cloud.mp hy).symm.trans (mem_cloud.mp hx))
  have hb := card_le_card (union_subset hi hsub)
  rw [card_union_of_disjoint hd,cloud_card,cloud_card] at hb
  omega

end LightEFTSpanners.VertexLower
