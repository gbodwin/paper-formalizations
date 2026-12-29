import Source.Halt
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} {m h : ℕ} {B : Cells I m}
    {b : Fin m → V} {d : J → V → ℝ} {tag : I → J}
    {S : Finset (Link m)} {τ ε : ℝ} {M : Fin m → Finset (Fin m)} {R : V → V → Prop}

theorem active_count (B : Cells I m) (u : ∀ i, ((B.filter fun x => x.1=i).card:ℝ)*ε ≤ ε+2*τ) :
    (B.card:ℝ)*ε ≤ (B.image Prod.fst).card*(ε+2*τ) := by
  have e : B.card = ∑ i ∈ B.image Prod.fst, (B.filter fun x => x.1=i).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ hx => mem_image_of_mem _ hx)
  rw [e,Nat.cast_sum,sum_mul]
  exact (sum_le_sum (fun i _ => u i)).trans_eq (by rw [sum_const,nsmul_eq_mul])

variable [DecidableEq V] [Fintype V]

theorem common (T : Finset I) (q : I → Tile V h) (hs : ∀ i, (q i).heads.card = h)
    (p : T.Nonempty) (hh : 0<h) :
    ∃ a : V, let Q := T.filter fun i => a ∈ (q i).heads
             Q.Nonempty ∧ T.card*h ≤ Fintype.card V * Q.card := by
  obtain ⟨i,hi⟩ := p
  let f (x : V) := (T.filter fun j => x ∈ (q j).heads).card
  obtain ⟨a,_,u⟩ := exists_max_image univ f
    ⟨(q i).front ⟨0,hh⟩,mem_univ _⟩
  have b : T.card*h ≤ Fintype.card V * f a := calc
    _ = ∑ j ∈ T, ∑ x : V, if x ∈ (q j).heads then 1 else 0 := by simp [hs]
    _ = ∑ x, f x := by rw [sum_comm]; simp [f]
    _ ≤ ∑ _ : V, f a := sum_le_sum u
    _ = _ := by simp
  exact ⟨a,card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos (card_pos.mpr ⟨i,hi⟩) hh).trans_le b)),b⟩

theorem lemma25 (s : Shortcuts R b S M)
    (z : stopped (allowed b d tag S τ) B) (e : 0 < ε) (t : 0 ≤ τ)
    {q : I → Tile V h} (g : ∀ i, Good R (d (tag i)) ε (q i))
    (inc : ∀ x ∈ B, b x.2 ∈ (q x.1).tails) (p : B.Nonempty) (hh : 0<h) :
    ∃ (a : V) (Q : Finset I), Q.Nonempty ∧
      (∀ i ∈ Q, a ∈ (q i).heads ∧ ∃ x, (i,x) ∈ B) ∧
      (B.card:ℝ)*ε*h ≤ Fintype.card V * (Q.card:ℝ) * (ε+2*τ) := by
  obtain ⟨a,r,k⟩ := common (B.image Prod.fst) q (fun i => (g i).heads) (p.image _) hh
  have u := active_count B (survivor s z e t g inc)
  refine ⟨a,_,r,?_,?_⟩
  · intro i hi
    obtain ⟨x,l⟩ := mem_filter.mp hi
    obtain ⟨⟨j,y⟩,v,w⟩ := mem_image.mp x
    exact ⟨l,y,by change j=i at w; subst i; exact v⟩
  have n := Nat.cast_le (α:=ℝ) |>.mpr k
  rw [Nat.cast_mul,Nat.cast_mul] at n
  exact (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg h)).trans
    ((mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right n (by positivity)))
end Directed.Source
