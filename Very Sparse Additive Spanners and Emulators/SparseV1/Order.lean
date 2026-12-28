import SparseV1.Chain
namespace SparseV1.Rail
open SimpleGraph
variable {B q : ℕ}

theorem edge_cut {u v : V B q} (h : link u v) :
    ∃ P : V B q → Prop, ¬(P u ↔ P v) ∧
      ∀ a b, link a b → (a = u → b ≠ v) → (P a ↔ P b) := by
  by_cases hv : role v = 0
  · suffices ∃ k, ¬(height u ≤ k ↔ height v ≤ k) ∧
        ∀ a b, link a b → ¬(height a ≤ k ↔ height b ≤ k) → a = u ∧ b = v by
      obtain ⟨k,hk,he⟩ := this
      refine ⟨fun w => height w ≤ k,hk,?_⟩
      intro a b hab hn
      by_contra hne
      exact hn (he a b hab hne).1 (he a b hab hne).2
    rcases h with ⟨hp,hr,_⟩|⟨hp,hr,_⟩
    · refine ⟨2*pos u,by simp [height,hr,hv,← hp],?_⟩
      intro a b hab hne
      unfold link at hab
      have ha : role a = 1 := by omega
      simp only [height,ha,ite_false,one_ne_zero] at hne
      split at hne <;> exact ⟨ext (by omega) (ha.trans hr.symm),ext (by omega) (by omega)⟩
    · refine ⟨2*pos u+1,by simp [height,hr,hv,← hp];omega,?_⟩
      intro a b hab hne
      unfold link at hab
      have ha : role a = 1 := by omega
      simp only [height,ha,ite_false,one_ne_zero] at hne
      split at hne <;> exact ⟨ext (by omega) (ha.trans hr.symm),ext (by omega) (by omega)⟩
  have hu : u ≠ v := by intro he;subst v;unfold link at h;omega
  refine ⟨fun x => x = v,by simp [hu],?_⟩
  intro a b hab hn
  constructor
  · rintro rfl;unfold link at h hab;omega
  · rintro rfl
    apply False.elim
    apply hn _ rfl
    unfold link at h hab
    exact ext (by omega) (by omega)

theorem cannot_skip {K : SimpleGraph (V B q)} (sub : K ≤ base B q)
    {u v} (he : (base B q).Adj u v) (hn : ¬K.Adj u v) : ¬K.Reachable u v := by
  have forward (x y : V B q) (h : link x y) (miss : ¬K.Adj x y) :
      ¬K.Reachable x y := by
    obtain ⟨P,ne,sep⟩ := edge_cut h
    have step (a b) (ha : K.Adj a b) : P a ↔ P b := by
      rcases sub ha with h'|h'
      · exact sep a b h' (by rintro rfl rfl;contradiction)
      exact (sep b a h' (by rintro rfl rfl;exact miss ha.symm)).symm
    have all {a b} (p : K.Walk a b) : P a ↔ P b := by
      induction p with
      | nil => rfl
      | cons h p ih => exact (step _ _ h).trans ih
    rintro ⟨p⟩
    exact ne (all p)
  rcases he with h|h
  · exact forward _ _ h hn
  exact fun r => forward _ _ h (fun h' => hn h'.symm) r.symm

/-- Sufficient edge-by-edge conditions for a legal greedy order. Process
all retained edges in any order, then all other input edges in any order. -/
def TwoPhases (G H : SimpleGraph (V B q)) (stretch : ℕ) : Prop :=
  H ≤ G ∧ (∀ K ≤ H, ∀ x y, H.Adj x y → ¬K.Adj x y → ¬K.Reachable x y) ∧
    ∀ x y, G.Adj x y → H.edist x y ≤ stretch

theorem order (B : ℕ) (hq : 5 ≤ q) {s : ℕ} (hs : 2 ≤ s) :
    TwoPhases (input B q) (base B q) s :=
  ⟨sub,fun _ h _ _ => cannot_skip h,fun _ _ h =>
    (mult hq h).trans (by exact_mod_cast hs)⟩
end SparseV1.Rail
