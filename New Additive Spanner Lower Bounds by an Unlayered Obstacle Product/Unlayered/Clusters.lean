import Unlayered.Preservers
namespace Unlayered.Stretch
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {x y z : V} {E F : Finset (Sym2 V)} {k l : ℕ}

def Near (G : SimpleGraph V) (E : Finset (Sym2 V)) (x y : V) (k : ℕ) :=
  ∃ p : G.Walk x y, p.length ≤ k ∧ ∀ e ∈ p.edges, e ∈ E

theorem Near.refl : Near G E x x k := ⟨.nil,by simp⟩
theorem Near.symm (h : Near G E x y k) : Near G E y x k := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p.reverse,by simpa using hp,fun e h => he _ (by simpa using h)⟩
theorem Near.add (h : Near G E x y k) (h' : Near G E y z l) : Near G E x z (k+l) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  refine ⟨p.append q,by rw [Walk.length_append];omega,?_⟩
  intro e hm
  rw [Walk.edges_append,List.mem_append] at hm
  exact hm.elim (he _) (hf _)
theorem Near.mono (h : Near G E x y k) (he : E ⊆ F) (hl : k ≤ l) : Near G F x y l := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp.trans hl,fun _ hm => he (h _ hm)⟩

def grow (G : SimpleGraph V) (U S : Finset V) :=
  U.filter fun v => v ∈ S ∨ ∃ u ∈ S, G.Adj u v

def ball (G : SimpleGraph V) (U : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | r+1 => grow G U (ball G U x r)

variable {U : Finset V}
theorem subset (hx : x ∈ U) (G : SimpleGraph V) (r : ℕ) : ball G U x r ⊆ U := by
  cases r with
  | zero => simpa [ball]
  | succ => exact filter_subset .. 

theorem nested (hx : x ∈ U) (G : SimpleGraph V) (r : ℕ) :
    ball G U x r ⊆ ball G U x (r+1) :=
  fun _ hu => mem_filter.mpr ⟨subset hx G r hu, .inl hu⟩

theorem center (hx : x ∈ U) (G : SimpleGraph V) (r : ℕ) : x ∈ ball G U x r := by
  induction r with
  | zero => simp [ball]
  | succ r ih => exact nested hx G r ih

theorem small (hx : x ∈ U) (G : SimpleGraph V) (h : U.card < 2^k) :
    ∃ j < k, (ball G U x (j+1)).card ≤ 2*(ball G U x j).card := by
  by_contra! hn
  have aux (r : ℕ) (hr : r ≤ k) : 2^r ≤ (ball G U x r).card := by
    induction r with
    | zero => simp [ball]
    | succ r ih =>
      rw [pow_succ',mul_comm 2] 
      have hm := Nat.mul_le_mul_left 2 (ih (by omega))
      have := hn r hr
      omega
  exact (not_lt_of_ge ((aux k le_rfl).trans (card_le_card (subset hx G k)))) h

theorem tree (hx : x ∈ U) (G : SimpleGraph V) (r : ℕ) :
    ∃ E : Finset (Sym2 V), E.card ≤ (ball G U x r).card ∧
      (∀ e ∈ E, e ∈ G.edgeSet) ∧ ∀ v ∈ ball G U x r, Near G E x v r := by
  induction r with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    intro v hv
    simp [ball] at hv
    subst v;exact Near.refl
  | succ r ih =>
    obtain ⟨E,hE,hg,hh⟩ := ih
    let S := ball G U x r
    let T := ball G U x (r+1)
    have hst : S ⊆ T := nested hx G r
    have aux : ∀ v ∈ T \ S, ∃ u ∈ S, G.Adj u v := by
      intro v hv
      obtain ⟨ht,hs⟩ := mem_sdiff.mp hv
      exact (mem_filter.mp ht).2.resolve_left hs
    choose! f hf hfg using aux
    let F := (T \ S).image (fun v => s(f v,v))
    refine ⟨E ∪ F,?_,?_,?_⟩
    · have h₁ : F.card ≤ (T \ S).card := card_image_le
      have h₂ := card_sdiff_add_card_eq_card hst
      change E.card ≤ S.card at hE
      change _ ≤ T.card
      exact (card_union_le ..).trans (by omega)
    · intro e he
      rcases mem_union.mp he with he|he
      · exact hg e he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      exact hfg v hv
    · intro v hv
      by_cases hs : v ∈ S
      · exact (hh v hs).mono subset_union_left (by omega)
      have hm : v ∈ T \ S := mem_sdiff.mpr ⟨hv,hs⟩
      have hl : Near G (E ∪ F) (f v) v 1 := by
        refine ⟨(hfg v hm).toWalk,by simp,?_⟩
        intro e he
        simp [Adj.toWalk] at he
        subst e
        exact mem_union_right _ (mem_image_of_mem _ hm)
      exact ((hh (f v) (hf v hm)).mono subset_union_left le_rfl).add hl
end
end Unlayered.Stretch
