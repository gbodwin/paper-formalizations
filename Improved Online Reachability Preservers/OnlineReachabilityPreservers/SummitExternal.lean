import OnlineReachabilityPreservers.LedgerChoice

/-! An external row can be required to have no early intersection
with any reserved row. The same holds for later intersections of the
second row. Each requirement costs at most one choice per reserve. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Finset Ledger Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p D L h : ℕ} {rows : Fin p → List (Fin n)}
  {i j : Fin p} {y z : Fin n} {B : Finset (Fin p)}

theorem avoid {T : Type*} [Fintype T] [DecidableEq T]
    (B : Finset T) (small : B.card ≤ h) (bad : T → Fin D → Prop)
    (one : ∀ r ∈ B, ∀ u v, bad r u → bad r v → u = v) :
    ∃ q : Fin (D-h) ↪ Fin D, ∀ t, ∀ r ∈ B, ¬bad r (q t) := by
  classical
  let F (r : T) := univ.filter (bad r)
  have bound := card_biUnion_le_card_mul B F 1 (fun r m =>
    card_le_one.mpr (fun _ u _ v => one r m _ _ (mem_filter.mp u).2 (mem_filter.mp v).2))
  let G := (univ : Finset (Fin D)) \ B.biUnion F
  have big : (univ : Finset (Fin D)).card ≤ G.card + (B.biUnion F).card :=
    card_le_card_sdiff_add_card
  rw [card_univ,Fintype.card_fin] at big
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (D-h)) (β := ↥G)
    (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  exact ⟨q.trans (Function.Embedding.subtype _),fun t r m bad =>
    (mem_sdiff.mp (q t).property).2 (mem_biUnion.mpr ⟨r,m,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)⟩

theorem later (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (on : y ∈ rows i) (big : D+h+4 < (wideRows rows L y).card)
    (B : Finset (Fin p)) (cost : B.card ≤ h) :
    ∃ g : Fin (D-h) ↪ Fin p, ∀ k, g k ∉ B ∧ Single rows i (g k) y ∧
      ∃ u : Fin L ↪ Fin n, ∀ l, Before rows (g k) y (u l) ∧ ∀ r ∈ B, u l ∉ rows r := by
  obtain ⟨j,hj⟩ := continuations ss free on big B cost
  choose v hv using fun t => (hj t).2.2
  let bad (r : Fin p) (t : Fin D) := ∃ l, v t l ∈ rows r
  have one (r) (m : r ∈ B) (a b) (ha : bad r a) (hb : bad r b) : a = b := by
    obtain ⟨u,mu⟩ := ha
    obtain ⟨w,mw⟩ := hb
    apply j.injective
    by_cases e : v a u = v b w
    · exact parallel free (hv a u) (e.symm ▸ hv b w : Before rows (j b) y (v a u))
    have ar : j a ≠ r := fun eq => (hj a).1 (eq.symm ▸ m)
    have br : j b ≠ r := fun eq => (hj b).1 (eq.symm ▸ m)
    by_contra ne
    rcases listBefore_total (paths := rows) mu mw e with f|f
    · exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge ar (Ne.symm ne) br (hv a u) f (hv b w))
    exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge br ne ar (hv b w) f (hv a u))
  obtain ⟨q,safe⟩ := avoid B cost bad one
  exact ⟨q.trans j,fun t => ⟨(hj _).1,(hj _).2.1,v (q t),
    fun l => ⟨hv _ _,fun r m hit => safe t r m ⟨l,hit⟩⟩⟩⟩

theorem earlier (free : BridgeFree (Before rows) (h+5)) (rich : Rich rows (D+h+4))
    (on : z ∈ rows j) (i : Fin p) (B : Finset (Fin p)) (cost : B.card ≤ h) :
    ∃ c : Fin (D-h) ↪ Fin p, ∀ l, c l ∉ B ∧ c l ≠ i ∧ Single rows j (c l) z ∧
      z ∈ rows (c l) ∧ ∀ x, Before rows (c l) x z → ∀ r ∈ B, x ∉ rows r := by
  obtain ⟨g,ok⟩ := external free rich on i B cost
  let bad (r : Fin p) (t : Fin D) := ∃ x ∈ rows r, Before rows (g t) x z
  have one (r) (m : r ∈ B) (a b) (ha : bad r a) (hb : bad r b) : a = b := by
    obtain ⟨u,mu,uz⟩ := ha
    obtain ⟨w,mw,wz⟩ := hb
    apply g.injective
    by_cases e : u = w
    · subst w; exact parallel free uz wz
    have ar : g a ≠ r := fun eq => (ok a).1 (eq.symm ▸ m)
    have br : g b ≠ r := fun eq => (ok b).1 (eq.symm ▸ m)
    by_contra ne
    rcases listBefore_total (paths := rows) mu mw e with f|f
    · exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge br.symm ar ne f wz uz)
    exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge ar.symm br (Ne.symm ne) f uz wz)
  obtain ⟨q,safe⟩ := avoid B cost bad one
  exact ⟨q.trans g,fun t => ⟨(ok _).1,(ok _).2.1,(ok _).2.2.1,(ok _).2.2.2,
    fun x path r m hit => safe t r m ⟨x,hit,path⟩⟩⟩

end OnlineReachabilityPreservers.Detour.Summit
