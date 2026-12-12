import OnlineReachabilityPreservers.RavelMatching

/-! At each source the nonzero charged keys of either parity give
a matching on the original input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

theorem parity (pos : 0 < L) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hx : x ∈ rest kept L i) (s : Finset (Fin (n+1))) (r : ℕ)
    (hs : ∀ k ∈ s, k ∈ lower kept L i x ∧ k.val ≠ 0 ∧ k.val % 2 = r) :
    s.card ≤ width rows L i x := by
  classical
  let _ : Nonempty (Fin n) := ⟨x⟩
  have pick (k) (hk : k ∈ s) := via_of_key ss sub free unique safe hx (hs k hk).1 (hs k hk).2.1
  choose! y t spec using pick
  let f (k) := (y k,t k)
  have left {a b} (ha : a ∈ s) (hb : b ∈ s) (e : y a = y b) : a = b :=
    (spec a ha).1.symm.trans ((congrArg (key kept L i) e).trans (spec b hb).1)
  have inj : Set.InjOn f ↑s := fun _ ha _ hb e => left ha hb (congrArg Prod.fst e)
  rw [← card_image_of_injOn inj]
  apply le_width
  constructor
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (spec a ha).2.2.2
  · intro z hz w hw eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    exact congrArg f (left ha hb eq)
  intro z hz w hw eq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  obtain ⟨_,ta,ea,_⟩ := spec a ha
  obtain ⟨_,tb,eb,_⟩ := spec b hb
  have ab := near pos (sub i) (ss i) ta tb eq
  have ba := near pos (sub i) (ss i) tb ta eq.symm
  have pa := (hs a ha).2.2
  have pb := (hs b hb).2.2
  exact congrArg f (Fin.ext (by omega))

theorem bound (pos : 0 < L) (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hx : x ∈ rest kept L i) :
    (lower kept L i x).card ≤ 1 + 2 * width rows L i x := by
  let s := lower kept L i x
  let part (r : ℕ) := s.filter fun k => k.val ≠ 0 ∧ k.val % 2 = r
  have few (r) : (part r).card ≤ width rows L i x :=
    parity pos ss sub free unique safe hx _ r fun _ h => mem_filter.mp h
  have sub' : s ⊆ insert 0 (part 0 ∪ part 1) := by
    intro k hk
    by_cases z : k.val = 0
    · exact mem_insert.mpr (.inl (Fin.ext z))
    refine mem_insert.mpr (.inr (mem_union.mpr ?_))
    rcases show k.val % 2 = 0 ∨ k.val % 2 = 1 by omega with e|e
    · exact .inl (mem_filter.mpr ⟨hk,z,e⟩)
    exact .inr (mem_filter.mpr ⟨hk,z,e⟩)
  have := (card_le_card sub').trans (card_insert_le ..)
  have := card_union_le (part 0) (part 1)
  change s.card ≤ _
  have := few 0
  have := few 1
  omega

end OnlineReachabilityPreservers.Ravel
