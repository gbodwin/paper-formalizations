import OnlineReachabilityPreservers.PeelAverage

/-! Each blocked color gives a different set through the new point.
The sets for two colors meet only at that point. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {α : Type*} [DecidableEq α] {r : ℕ} {E : Finset (Finset α)} {S D : Finset α}

def Star (E : Finset (Finset α)) (S : Finset α) (x : α) (r : ℕ) : Prop :=
  ∃ e : Fin r → Finset α, (∀ c, e c ∈ E ∧ e c ⊆ S ∧ x ∈ e c) ∧
    ∀ c b, c ≠ b → ∀ y ∈ e c, y ∈ e b → y = x

def Valid (E : Finset (Finset α)) (S D : Finset α) (f : α → Fin r) : Prop :=
  ∀ e ∈ E, e ⊆ S → ∀ c, (∀ y ∈ e, f y = c) → ∃ y ∈ e, y ∈ D

theorem restore {x : α} {f : α → Fin r} (valid : Valid E (S.erase x) D f)
    (sparse : ¬ Star E S x r) : ∃ g : α → Fin r, Valid E S D g := by
  classical
  by_contra fail
  have blocked (c : Fin r) : ∃ e ∈ E, e ⊆ S ∧ x ∈ e ∧ ∀ y ∈ e, y ≠ x → f y = c := by
    have no : ¬ Valid E S D (Function.update f x c) := fun ok => fail ⟨_,ok⟩
    unfold Valid at no
    push Not at no
    obtain ⟨e,m,sub,b,same,clear⟩ := no
    have rest (y) (hy : y ∈ e) (ne : y ≠ x) : f y = b := by
      simpa only [Function.update_of_ne ne] using same y hy
    have on : x ∈ e := by
      by_contra off
      have diff (y) (hy : y ∈ e) : y ≠ x := fun eq => off (eq ▸ hy)
      obtain ⟨y,hy,del⟩ := valid e m (fun y h => mem_erase.mpr ⟨diff y h,sub h⟩)
        b (fun y h => rest y h (diff y h))
      exact clear y hy del
    have eq : c = b := by simpa using same x on
    exact ⟨e,m,sub,on,eq.symm ▸ rest⟩
  choose e belongs sub on same using blocked
  apply sparse
  refine ⟨e,fun c => ⟨belongs c,sub c,on c⟩,?_⟩
  intro c b diff y left right
  by_contra ne
  exact diff ((same c y left ne).symm.trans (same b y right ne))

/-- The weight test need only hold on large subsets where every point
centers a star. Smaller nonempty subsets of the forbidden sets may be
used as common certificates for multiple obstructions. -/
def Test (U : Finset α) (E : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ S ⊆ U, U.card < 2*S.card → (∀ x ∈ S, Star E S x r) →
    ∃ (d : ℕ) (C : Finset (Finset α)), (∀ a ∈ C, a.Nonempty) ∧
      (∀ e ∈ E, e ⊆ S → ∃ a ∈ C, a ⊆ e) ∧
      2*(∑ a ∈ C, r^(d+1-a.card)) ≤ r^d*U.card

theorem color [Fintype α] {U : Finset α} (large : ∀ e ∈ E, e.Nonempty)
    (pos : 0 < r) (test : Test U E r) (sub : S ⊆ U) :
    ∃ (f : α → Fin r) (D : Finset α), 2*D.card ≤ U.card ∧ Valid E S D f := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : 2*S.card ≤ U.card
    · refine ⟨fun _ => ⟨0,pos⟩,S,small,?_⟩
      intro e m inside _ _
      obtain ⟨x,hx⟩ := large _ m
      exact ⟨x,hx,inside hx⟩
    by_cases rich : ∀ x ∈ S, Star E S x r
    · obtain ⟨d,C,ok,hit,bound⟩ := test S sub (by omega) rich
      obtain ⟨f,D,size,good⟩ := color_exceptions C pos ok bound
      refine ⟨f,D,size,?_⟩
      intro e m inside c same
      obtain ⟨a,mem,part⟩ := hit e m inside
      obtain ⟨x,hx,del⟩ := good a mem c (fun y hy => same y (part hy))
      exact ⟨x,part hx,del⟩
    push Not at rich
    obtain ⟨x,hx,sparse⟩ := rich
    obtain ⟨f,D,size,valid⟩ := ih (S.erase x) (erase_ssubset hx) ((erase_subset ..).trans sub)
    obtain ⟨g,good⟩ := restore valid sparse
    exact ⟨g,D,size,good⟩

end OnlineReachabilityPreservers.Peel
