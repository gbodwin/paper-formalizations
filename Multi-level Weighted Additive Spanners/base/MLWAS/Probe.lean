import MLWAS.CutRate
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}

def forced (G : Graph V) (S : Finset V) : Edges V :=
  G.E.filter fun e => ¬Spans G (G.E.erase e) (2*G.W) S

omit [Fintype V] in
theorem expand (ok : Spans G K (2*G.W) S) (sub : K ⊆ H) (h : H ⊆ G.E) :
    Spans G H (2*G.W) S := by
  refine ⟨h,?_⟩
  intro x hx y hy l r
  obtain ⟨_,p,t⟩ := ok.2 x hx y hy _ r
  exact ⟨_,p.mono sub,t⟩

omit [Fintype V] in
theorem required (ok : Spans G K (2*G.W) S) : forced G S ⊆ K := by
  intro e m
  obtain ⟨_,no⟩ := mem_filter.mp m
  by_contra h
  apply no (expand ok _ (erase_subset ..))
  intro f hf
  exact mem_erase.mpr ⟨fun eq => h (eq ▸ hf),ok.1 hf⟩

def step (G : Graph V) (S : Finset V) (q : ℕ) (H J : Edges V) :=
  let B := (G.E ∩ J) \ H
  if B.card ≤ q ∧ ¬Spans G (G.E \ B) (2*G.W) S then H ∪ B else H

def scan (G : Graph V) (S : Finset V) (q : ℕ) (H : Edges V) (l : List (Edges V)) :=
  l.foldl (step G S q) H

omit [Fintype V] in
theorem step_ok (ok : Spans G K (2*G.W) S) (sub : H ⊆ G.E) (q : ℕ) (J : Edges V) :
    let Y := step G S q H J
    H ⊆ Y ∧ Y ⊆ G.E ∧ Y.card + q*(K \ Y).card ≤ H.card + q*(K \ H).card := by
  simp only [step]
  split
  next a =>
    let B := (G.E ∩ J) \ H
    have meet : ∃ e ∈ K, e ∈ B := by
      by_contra! h
      exact a.2 (expand ok (fun e u => mem_sdiff.mpr ⟨ok.1 u,h e u⟩) sdiff_subset)
    obtain ⟨e,hk,hb⟩ := meet
    have dec : (K \ (H ∪ B)).card < (K \ H).card := by
      apply card_lt_card
      refine ⟨sdiff_subset_sdiff Subset.rfl subset_union_left,fun u => ?_⟩
      exact (mem_sdiff.mp (u (show e ∈ K \ H from mem_sdiff.mpr ⟨hk,(mem_sdiff.mp hb).2⟩))).2
        (mem_union_right _ hb)
    refine ⟨subset_union_left,union_subset sub (fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1),?_⟩
    have b := Nat.mul_le_mul_left q dec
    rw [Nat.mul_succ] at b
    have u := (card_union_le H B).trans (Nat.add_le_add_left a.1 H.card)
    change (H ∪ B).card + q*(K \ (H ∪ B)).card ≤ _
    omega
  exact ⟨Subset.rfl,sub,le_rfl⟩

omit [Fintype V] in
theorem scan_ok (ok : Spans G K (2*G.W) S) (sub : H ⊆ G.E) (q : ℕ) (l : List (Edges V)) :
    let Y := scan G S q H l
    H ⊆ Y ∧ Y ⊆ G.E ∧ Y.card + q*(K \ Y).card ≤ H.card + q*(K \ H).card := by
  induction l generalizing H with
  | nil => exact ⟨Subset.rfl,sub,le_rfl⟩
  | cons J l ih =>
    obtain ⟨a,b,c⟩ := step_ok ok sub q J
    obtain ⟨d,e,f⟩ := ih b
    exact ⟨a.trans d,e,f.trans c⟩

def start (G : Graph V) (S : Finset V) (q : ℕ) :=
  scan G S q (forced G S) (univ.toList.map fun x : V => G.E.filter fun e => x ∈ e)

theorem start_ok (ok : Spans G K (2*G.W) S) (pos : 0 < q) :
    let Y := start G S q
    forced G S ⊆ Y ∧ Y ⊆ G.E ∧ Y.card + q*(K \ Y).card ≤ q*K.card := by
  unfold start
  have u := required ok
  obtain ⟨a,b,c⟩ := scan_ok ok (u.trans ok.1) q (univ.toList.map fun x : V => G.E.filter fun e => x ∈ e)
  refine ⟨a,b,c.trans ?_⟩
  have eq := card_sdiff_add_card_inter K (forced G S)
  rw [inter_eq_right.mpr u,add_comm] at eq
  conv_rhs => rw [← eq,mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _

end
end MLWAS.Continuous.Probe

