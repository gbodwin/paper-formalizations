import OnlineReachabilityPreservers.WillowAshView

/-! Force a scored nest against simultaneous exclusions of scores, vertices and rows. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {h r M : ℕ} {f : Score n p} {S : Finset (Cell n p)}

def key (f : Score n p) (j : Fin 3) (v : Cell n p) : Label n p :=
  if j = 0 then .inl ⟨min (f v.1 v.2) n,Nat.lt_succ_of_le (min_le_right ..)⟩
  else if j = 1 then .inr (.inl v.2) else .inr (.inr v.1)

def Strong (src : Family n p) (W h : ℕ) (f : Score n p) (S : Finset (Cell n p)) (v : Cell n p) :=
  ∀ D : Fin 3 → Finset (Label n p), (∀ j, (D j).card ≤ h) →
    ∃ x, Nest src (view src (allow (key f) S v D)) W f v.1 v.2 x

noncomputable def step (src : Family n p) (W h : ℕ) (f : Score n p) (S : Finset (Cell n p)) :=
  S.filter (Strong src W h f S)

def cost (r h : ℕ) := loss (r * (4*h)^3)

theorem one (s : Sound src) (ph : 0 < h) (hp : 0 < p) (long : p ≤ M)
    (cap : mass src ≤ M) (fail : ¬ RowBand.Flat n p 6 M (cost r h))
    (q : Window src (view src S) (M/p) f) (sub : S ⊆ pieceIncidences src univ) :
    r*(S \ step src (M/p) h f S).card < M := by
  by_contra! high
  let A := S \ step src (M/p) h f S
  have masks (v : Cell n p) : ∃ D : Fin 3 → Finset (Label n p), (∀ l, (D l).card ≤ h) ∧
      (v ∈ A → ∀ x, ¬ Nest src (view src (allow (key f) S v D)) (M/p) f v.1 v.2 x) := by
    by_cases on : v ∈ A
    · obtain ⟨a,b⟩ := mem_sdiff.mp on
      have bad : ¬ Strong src (M/p) h f S v := fun yes => b (mem_filter.mpr ⟨a,yes⟩)
      unfold Strong at bad
      push Not at bad
      obtain ⟨D,hd,no⟩ := bad
      exact ⟨D,hd,fun _ => no⟩
    exact ⟨fun _ => ∅,by simp,fun hit => (on hit).elim⟩
  choose D small deny using masks
  obtain ⟨T,part,low,good⟩ := pick_many A ph (key f) D (fun v _ => small v) univ
  rw [card_univ,Fintype.card_fin] at low
  have below : T ⊆ S := part.trans sdiff_subset
  refine fail (retained s (below.trans sub) hp long cap
    ((high.trans (Nat.mul_le_mul_left _ low)).trans_eq (mul_assoc ..).symm)
    (q.down s below) ?_)
  intro v hit x e
  apply deny v (part hit) x (e.mono s ?_)
  exact fun u on => allowed.mpr ⟨below on,fun l => good v hit u on l (mem_univ _)⟩

theorem choose_next (s : Sound src) (q : Window src (view src S) W f)
    {v : Cell n p} (strong : Strong src W h f S v)
    (A : Finset ℕ) (ha : A.card ≤ h)
    (B : Finset (Fin n)) (hb : B.card ≤ h) (C : Finset (Fin p)) (hc : C.card ≤ h) :
    ∃ x, (v.1,x) ∈ S ∧ f v.1 x ∉ A ∧
      Nest src (view src (allow (key f) S v (masks A B C))) W f v.1 v.2 x := by
  have size (l) : (masks A B C l).card ≤ h := by
    unfold masks
    split_ifs <;> exact card_image_le.trans (by assumption)
  obtain ⟨x,e⟩ := strong _ size
  obtain ⟨on,ne⟩ := e.contact
  obtain ⟨m,good⟩ := allowed.mp on
  refine ⟨x,m,?_,e⟩
  rcases good 0 with same|off
  · have trim (y) : min (f v.1 y) n = f v.1 y := by
      have len : (src v.1).length ≤ n := by
        rw [← List.toFinset_card_of_nodup (s.1 _)]
        simpa using card_le_univ (src v.1).toFinset
      exact min_eq_left ((q.cap _ _).trans ((Nat.div_le_self ..).trans len))
    simp [key,trim] at same
    exact (ne same.symm).elim
  intro bad
  apply off
  simp only [masks,key,↓reduceIte]
  exact mem_image.mpr ⟨_,bad,rfl⟩

end OnlineReachabilityPreservers.Ash
