import Source.Base
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] {h D : ℕ}
    {d : J → V → ℝ} {tag : I → J} {q : I → Tile V h}
    {G : V → V → Prop} {U : Finset V} {ε τ : ℝ}

def Alternative (c n h D : ℕ) (ε τ v : ℝ) :=
  (c:ℝ)*τ ≤ 8*h*(D+1:ℝ)*v ∨
  (c:ℝ)*ε*h*(h*ε-τ) ≤ 2*n*(ε+2*τ)*(D+2:ℝ)*v

theorem dichotomy (j : I) (e : 0 < ε) (t : 0 ≤ τ) (gap : τ ≤ h*ε) (hh : 0<h)
    (g : ∀ i, Good (Rel G U) (d (tag i)) ε (q i))
    (dis : ∀ i j, tag i = tag j → ∀ u ∈ (q i).used, u ∈ (q j).used → i=j)
    (hd : h ≤ 2^D) :
    ∃ v w, Rel G U v w ∧ Alternative (links q j).card (Fintype.card V) h D ε τ (value d v w) := by
  let b := (q j).back
  let A := links q j
  obtain ⟨S,M,ns,nm,edges,hop⟩ := Direct.lemma20 b hd (g j).order
  have s : Shortcuts (Rel G U) b S M := ⟨(g j).back,(g j).order,edges,hop⟩
  obtain ⟨B,k,r,z⟩ := complete (allowed b d tag S τ) A
  have l := (transcript r).2.1
  have pos := card_pos.mpr (occupied hh q j)
  change 0 < A.card at pos
  by_cases long : A.card ≤ 2*k
  · obtain ⟨a,ha,u⟩ := lemma22 (legal_base g dis j) r (by omega)
    refine ⟨b a.1,b a.2,s.edges _ ha,.inl ?_⟩
    have v : 0 ≤ value d (b a.1) (b a.2) := sum_nonneg fun _ _ => le_max_left ..
    have ac := Nat.cast_le (α:=ℝ) |>.mpr long
    have sc := Nat.cast_le (α:=ℝ) |>.mpr ns
    push_cast at ac sc
    change (A.card:ℝ)*τ ≤ _
    linarith only [u,mul_le_mul_of_nonneg_right ac t,mul_le_mul_of_nonneg_right sc v]
  have inc : ∀ x ∈ B, b x.2 ∈ (q x.1).tails := fun x hx =>
    (mem_filter.mp ((transcript r).1 hx)).2
  obtain ⟨a,Q,p,hit,u⟩ := lemma25 s z e t g inc (card_pos.mp (by omega)) hh
  obtain ⟨v,w,rel,m⟩ := lemma23 s z g dis inc p hit (D+1) nm
  refine ⟨v,w,rel,.inr ?_⟩
  have a' : (A.card:ℝ) ≤ 2*B.card := by exact_mod_cast (by omega : A.card ≤ 2*B.card)
  have b' := mul_le_mul_of_nonneg_right a' (show 0 ≤ ε*h*(h*ε-τ) by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr gap))
  have c' := mul_le_mul_of_nonneg_right u (sub_nonneg.mpr gap)
  have d' := mul_le_mul_of_nonneg_left m (show 0 ≤ (Fintype.card V:ℝ)*(ε+2*τ) by positivity)
  change (A.card:ℝ)*ε*h*(h*ε-τ) ≤ _
  push_cast at d'
  linarith only [b',c',d']

theorem charging [Nonempty I] (e : 0 < ε) (t : 0 ≤ τ) (gap : τ ≤ h*ε) (hh : 0<h)
    (g : ∀ i, Good (Rel G U) (d (tag i)) ε (q i))
    (dis : ∀ i j, tag i = tag j → ∀ u ∈ (q i).used, u ∈ (q j).used → i=j)
    (hd : h ≤ 2^D) :
    ∃ c : ℕ, (Fintype.card I:ℝ)*h^2 ≤ Fintype.card V*(c:ℝ) ∧
      ∃ v w, Rel G U v w ∧ Alternative c (Fintype.card V) h D ε τ (value d v w) := by
  obtain ⟨j,r⟩ := base_count g
  exact ⟨_,r,dichotomy j e t gap hh g dis hd⟩
end Directed.Source
