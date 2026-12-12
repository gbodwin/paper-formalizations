import OnlineReachabilityPreservers.ForkMeet

/-! Count routes by a starting vertex and an external terminal row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p S D L h : ℕ} {rows : Fin p → List (Fin n)}

def incident (rows : Fin p → List (Fin n)) (z : Fin n) :=
  univ.filter fun i => z ∈ rows i

def Rich (rows : Fin p → List (Fin n)) (D : ℕ) : Prop :=
  ∀ ⦃j z⦄, z ∈ rows j → D+2 ≤ (incident rows z).card

theorem Rich.external (rich : Rich rows D) {j z} (on : z ∈ rows j) (i : Fin p) :
    ∃ r : Fin D ↪ Fin p, ∀ l, r l ≠ i ∧ r l ≠ j ∧ z ∈ rows (r l) := by
  let A := incident rows z
  let T := (A.erase i).erase j
  have size : D ≤ T.card := by
    have gap (B : Finset (Fin p)) (b : Fin p) : B.card ≤ (B.erase b).card + 1 :=
      (card_le_card (show B ⊆ insert b (B.erase b) from fun a ha =>
        mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,ha⟩))).trans
        (card_insert_le ..)
    have bound : D+2 ≤ A.card := rich on
    have := gap A i
    have := gap (A.erase i) j
    unfold T
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥T) (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun k => ?_⟩
  obtain ⟨cj,m⟩ := mem_erase.mp (f k).property
  obtain ⟨ci,a⟩ := mem_erase.mp m
  exact ⟨ci,cj,(mem_filter.mp a).2⟩

theorem count (free : BridgeFree (Before rows) (h+5)) (one : Linear rows) (rich : Rich rows D)
    (B : Finset (Fin p × Fin n))
    (start : ∀ t : B, ∃ f : Fin S ↪ Fin n, ∀ k, Locked rows t.val.1 (f k) t.val.2)
    (next : ∀ t : B, ∃ g : Fin D ↪ Fin p, ∀ k, t.val.1 ≠ g k ∧
      ∃ f : Fin L ↪ Fin n, ∀ l, Before rows (g k) t.val.2 (f l)) :
    B.card * S * D * L * D ≤ n*p := by
  choose f hf using start
  choose g hg using next
  choose u hu using fun t k => (hg t k).2
  choose r hr using fun t k l => rich.external (hu t k l).2.1 t.val.1
  let F : (((B × Fin S) × Fin D) × Fin L) × Fin D → Fin n × Fin p :=
    fun ⟨⟨⟨⟨t,s⟩,k⟩,l⟩,d⟩ => (f t s,r t k l d)
  have inj : Function.Injective F := by
    rintro ⟨⟨⟨⟨t,s⟩,k⟩,l⟩,d⟩ ⟨⟨⟨⟨v,a⟩,m⟩,q⟩,b⟩ same
    obtain ⟨left,right⟩ : f t s = f v a ∧ r t k l d = r v m q b := Prod.mk.inj same
    have first := hf v a
    have endv := hr v m q b
    rw [← left] at first
    rw [← right] at endv
    obtain ⟨ci,cj,zc⟩ := hr t k l d
    obtain ⟨mid,last⟩ := meet free one (hg t k).1 (hg v m).1 (hf t s) (hu t k l)
      first (hu v m q) ci cj endv.1 endv.2.1 zc endv.2.2
    have eq : t = v := by
      apply Subtype.ext
      refine Prod.ext ?_ mid
      by_contra diff
      exact listBefore_ne (hf t s).1 (one diff (hf t s).1.1 first.1.1
        (hf t s).1.2.1 (mid.symm ▸ first.1.2.1))
    subst v
    have eqk : k = m := by
      apply (g t).injective
      by_contra diff
      exact listBefore_ne (hu t k l) (one diff (hu t k l).1 (hu t m q).1
        (hu t k l).2.1 (last.symm ▸ (hu t m q).2.1))
    subst m
    have eql := (u t k).injective last
    subst q
    rw [(f t).injective left,(r t k l).injective right]
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective F inj

end OnlineReachabilityPreservers.Detour.Fork
