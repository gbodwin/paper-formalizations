import Source.Many
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} {m h : ℕ} {B : Cells I m}
    {b : Fin m → V} {d : J → V → ℝ} {tag : I → J}
    {S : Finset (Link m)} {τ ε : ℝ} {M : Fin m → Finset (Fin m)} {R : V → V → Prop}

structure Shortcuts (R : V → V → Prop) (b : Fin m → V)
    (S : Finset (Link m)) (M : Fin m → Finset (Fin m)) : Prop where
  inj : Function.Injective b
  order : ∀ x y, x ≤ y → R (b x) (b y)
  edges : ∀ e ∈ S, R (b e.1) (b e.2)
  hop : ∀ x y, R (b x) (b y) → ∃ z ∈ M x, (x,z) ∈ S ∧ (z,y) ∈ S

theorem quiet (z : stopped (allowed b d tag S τ) B) {i : I} {x : Fin m} (hx : (i,x) ∈ B)
    {e : Link m} (he : e ∈ S) (touch : x=e.1 ∨ x=e.2) :
    gain (d (tag i)) (b e.1) (b e.2) < τ :=
  lt_of_not_ge fun t => z _ hx e ⟨he,touch,t⟩

theorem local_range (s : Shortcuts R b S M)
    (z : stopped (allowed b d tag S τ) B) {i : I} {x y : Fin m}
    (hx : (i,x) ∈ B) (hy : (i,y) ∈ B) (r : R (b x) (b y)) :
    d (tag i) (b y) - d (tag i) (b x) < 2*τ := by
  obtain ⟨w,_,a,c⟩ := s.hop _ _ r
  have p : d (tag i) (b w) - d (tag i) (b x) < τ :=
    lt_of_le_of_lt (le_max_right ..) (quiet z hx a (.inl rfl))
  have q : d (tag i) (b y) - d (tag i) (b w) < τ :=
    lt_of_le_of_lt (le_max_right ..) (quiet z hy c (.inr rfl))
  linarith

theorem width {X : Type} {A : Finset X} (f : X → ℕ) (inj : Set.InjOn f ↑A)
    (e : 0 < ε) (t : 0 ≤ τ)
    (sep : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y → ((f y:ℝ)-f x)*ε < 2*τ) :
    (A.card:ℝ)*ε ≤ ε+2*τ := by
  by_cases u : A.Nonempty
  · obtain ⟨x,hx,p⟩ := exists_min_image A f u
    obtain ⟨y,hy,q⟩ := exists_max_image A f u
    have l := p y hy
    have c : A.card ≤ f y-f x+1 := by
      rw [← card_range (f y-f x+1)]
      apply card_le_card_of_injOn (fun a => f a-f x)
      · intro a ha
        exact mem_range.mpr (by dsimp; have := q a ha; omega)
      intro a ha a' ha' eq
      apply inj ha ha'
      dsimp only at eq
      have := p a ha
      have := p a' ha'
      omega
    have g := Nat.cast_le (α:=ℝ) |>.mpr c
    rw [Nat.cast_add,Nat.cast_sub l,Nat.cast_one] at g
    linarith [mul_le_mul_of_nonneg_right g e.le,sep x hx y hy l]
  rw [not_nonempty_iff_eq_empty.mp u,card_empty,Nat.cast_zero,zero_mul]
  linarith

theorem survivor [DecidableEq V] (s : Shortcuts R b S M)
    (z : stopped (allowed b d tag S τ) B) (e : 0 < ε) (t : 0 ≤ τ)
    {q : I → Tile V h} (g : ∀ i, Good R (d (tag i)) ε (q i))
    (inc : ∀ x ∈ B, b x.2 ∈ (q x.1).tails) (i : I) :
    ((B.filter fun x => x.1=i).card:ℝ)*ε ≤ ε+2*τ := by
  let T := B.filter fun x => x.1=i
  by_cases a : T.Nonempty
  · obtain ⟨w,hw⟩ := a
    have u (x : I × Fin m) (hx : x ∈ T) : b x.2 ∈ (q i).tails := by
      rw [← (mem_filter.mp hx).2]; exact inc x (mem_filter.mp hx).1
    obtain ⟨j,_,_⟩ := mem_image.mp (u w hw)
    have exists_f (x : I × Fin m) : ∃ j, x ∈ T → (q i).back j = b x.2 := by
      by_cases h : x ∈ T
      · obtain ⟨k,_,r⟩ := mem_image.mp (u x h)
        exact ⟨k,fun _ => r⟩
      exact ⟨j,fun h' => False.elim (h h')⟩
    choose f hf using exists_f
    apply width (A:=T) (fun x => (f x).val) _ e t
    · intro x hx y hy l
      have v := (g i).sep _ _ (show f x ≤ f y from l)
      have r := (g i).order _ _ (show f x ≤ f y from l)
      rw [hf x hx,hf y hy] at v r
      have k (p : I × Fin m) (hp : p ∈ T) : (i,p.2) ∈ B := by
        rw [← (mem_filter.mp hp).2]; exact (mem_filter.mp hp).1
      exact v.trans_lt (local_range s z (k x hx) (k y hy) r)
    intro x hx y hy eq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (s.inj ((hf x hx).symm.trans ((congrArg (q i).back (Fin.ext eq)).trans (hf y hy))))
  change (T.card:ℝ)*ε ≤ _
  rw [not_nonempty_iff_eq_empty.mp a,card_empty,Nat.cast_zero,zero_mul]
  linarith
end Directed.Source
