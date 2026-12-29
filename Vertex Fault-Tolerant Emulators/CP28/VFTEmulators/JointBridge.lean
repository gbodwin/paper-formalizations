import VFTEmulators.JointTrial

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ} {four : Bool}
local notation "n₀" => Fintype.card V

def bridge (G : Graph V) (N : V → Finset V) (four : Bool) (F : Finset V) (x y : V)
    (A : Graph V) := cost G (output N A) unitW F x y ≤ dist G unitW F x y + (slack four:ℝ≥0∞)

theorem neighbors (ok : Legal G d N) (hf : F.card ≤ f) (dx : dense G d x) :
    d ≤ (N x \ F).card+f := by
  have a := (ok x).2
  rw [min_eq_left (le_of_lt dx)] at a
  have b : (N x).card ≤ (N x \ F).card + F.card := card_le_card_sdiff_add_card
  omega

theorem connect (ok : Legal G d N) (hx : x ∉ F) (hy : y ∉ F)
    {i j : V} (hi : i ∈ N x \ F)
    (hj : j ∈ (if four then N y \ F else {y} : Finset V))
    {A : Graph V} (link : i = j ∨ s(i,j) ∈ A) : bridge G N four F x y A := by
  cases four
  · simp at hj
    subst j
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨g,h⟩ := goodPick ok _ a
    simp only [bridge,slack,Bool.false_eq_true,ite_false,Nat.cast_ofNat]
    apply plus_two hx b hy g (h.mono subset_union_left)
    by_cases eq : i = y
    · exact .inl eq
    exact .inr ⟨eq,mem_union_right _ (link.resolve_left eq)⟩
  simpa [bridge,slack,valid] using viaBox ok hx hy hi (by simpa using hj : j ∈ N y \ F) link

theorem densePair (ok : Legal G d N) (hn : 2 ≤ n₀) (hf : 1 ≤ f) (h : scaleOK four n₀ f d)
    (sz : F.card ≤ f) (hx : x ∉ F) (hy : y ∉ F) (dx : dense G d x) (dy : dense G d y) :
    1-1/(n₀:ℝ)^exponent f ≤ prob (coins V) (chance four n₀ d) (bridge G N four F x y) := by
  have sure (z : ∀ A, bridge G N four F x y A) :
      1-1/(n₀:ℝ)^exponent f ≤ prob (coins V) (chance four n₀ d) (bridge G N four F x y) := by
    rw [surely _ _ z];exact sub_le_self _ (by positivity)
  rcases lt_or_ge (raw four n₀ d) 1 with l|full
  · obtain ⟨large,three⟩ := nonfull hn hf h l
    let R : Finset V := if four then N y \ F else {y}
    by_cases k : Disjoint (N x \ F) R
    · apply trials hn (coinBox k) l
      · rw [sizeBox k]
        have q := countRate hf h large three (neighbors ok sz dx) (neighbors ok sz dy)
        unfold R
        cases four <;> simpa using q
      intro A hit
      obtain ⟨e,m,g⟩ := not_disjoint_iff.mp hit
      obtain ⟨⟨i,j⟩,w,rfl⟩ := mem_image.mp g
      exact connect ok hx hy (mem_product.mp w).1 (mem_product.mp w).2 (.inr m)
    obtain ⟨i,a,b⟩ := not_disjoint_iff.mp k
    exact sure fun _ => connect ok hx hy a b (.inl rfl)
  by_cases e : x = y
  · exact sure fun A => (shortcut (G:=G) (H:=output N A) hx hy (.inl e)).trans le_self_add
  apply fullTrial (by simpa [coins] using e : s(x,y) ∈ coins V) full
  intro A m
  exact (shortcut (G:=G) (H:=output N A) hx hy (.inr ⟨e,mem_union_right _ m⟩)).trans le_self_add

end
end VFTEmulators.Bern
