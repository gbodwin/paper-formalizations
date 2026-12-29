import IncomingRows

namespace GreedyShortcuts.ChainDistance.Context
open Finset DirectedPaths SimpleGraph ShortcutWalk CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- A representative covers all demands above any of its charged vertices.
After selecting it those vertices may be taken out of the budget. -/
theorem pack_representatives (P Q : V → Prop) (δ : ℕ) (hd : 0 < δ)
    (W : Finset V) (h : ∀ x, Q x → ∃ u, P u ∧ ∃ B : Finset V, B ⊆ W ∧
      δ ≤ B.card ∧ ∀ b ∈ B, Reachable T.G u b ∧ Reachable T.G b x) :
    ∃ S : Finset V, S.card * δ ≤ W.card ∧ (∀ u ∈ S, P u) ∧
      ∀ x, Q x → ∃ u ∈ S, Reachable T.G u x := by
  classical
  induction W using Finset.strongInductionOn generalizing Q with
  | _ W ih =>
    by_cases he : ∃ x, Q x
    · obtain ⟨x,hx⟩ := he
      obtain ⟨u,hu,B,hB,hc,hp⟩ := h x hx
      have hcard := Finset.card_sdiff_add_card_eq_card hB
      have hss : W \ B ⊂ W := Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr (by
        obtain ⟨b,hb⟩ := Finset.card_pos.mp (hd.trans_le hc)
        exact ⟨b,hB hb,fun hn => (Finset.mem_sdiff.mp hn).2 hb⟩)
      obtain ⟨S,hS,hP,hQ⟩ := ih (W \ B) hss (fun z => Q z ∧ ¬ Reachable T.G u z) (by
        rintro z ⟨hz,hn⟩
        obtain ⟨v,hv,C,hC,hcc,hcp⟩ := h z hz
        refine ⟨v,hv,C,?_,hcc,hcp⟩
        exact fun b hb => Finset.mem_sdiff.mpr ⟨hC hb, fun hm =>
          hn (reachable_trans (hp b hm).1 (hcp b hb).2)⟩)
      refine ⟨insert u S,?_,?_,?_⟩
      · apply (Nat.mul_le_mul_right δ (Finset.card_insert_le _ _)).trans
        rw [Nat.add_mul,Nat.one_mul]
        omega
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hm
        · exact hu
        · exact hP v hm
      · intro z hz
        by_cases hreach : Reachable T.G u z
        · exact ⟨u,Finset.mem_insert_self _ _,hreach⟩
        obtain ⟨b,hb,hr⟩ := hQ z ⟨hz,hreach⟩
        exact ⟨b,Finset.mem_insert_of_mem hb,hr⟩
    · exact ⟨∅,by simp,by simp,fun x hx => (he ⟨x,hx⟩).elim⟩

variable {H : Finset (V × V)} {s a z : V} {δ g : ℕ}

/-- An earliest high entry has no predecessor above its rank. -/
theorem minimal_high_entry (hH : H ⊆ candidates T.G) {x : V}
    (hx : (s,x) ∈ T.important) (m : ℕ) (hm : 0 < m) (hr : m ≤ T.distance H s x) :
    ∃ t, (s,t) ∈ T.important ∧ T.distance H s t = m ∧ Reachable T.G t x ∧
      ∀ y, Reachable T.G s y → Reachable T.G y t → T.distance H s y ≤ m := by
  classical
  let cone (v : V) := univ.filter (fun w => Reachable T.G w v)
  let X := univ.filter fun v => (s,v) ∈ T.important ∧
    Reachable T.G v x ∧ m ≤ T.distance H s v
  have hne : X.Nonempty := ⟨x,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hx,reachable_refl _ _,hr⟩⟩
  obtain ⟨t,ht,hl⟩ := Finset.exists_min_image X (fun v => (cone v).card) hne
  obtain ⟨hi,hreach,hprice⟩ := (Finset.mem_filter.mp ht).2
  have only (v : V) (hv : (s,v) ∈ T.important) (hvt : Reachable T.G v t)
      (hrv : m ≤ T.distance H s v) : v = t := by
    have hmem : v ∈ X := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hv,reachable_trans hvt hreach,hrv⟩
    have hsub : cone v ⊆ cone t := fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,reachable_trans (Finset.mem_filter.mp hy).2 hvt⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (hl v hmem)
    have htv : t ∈ cone v := heq.symm ▸ (show t ∈ cone t from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,reachable_refl _ _⟩)
    exact (acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hvt (Finset.mem_filter.mp htv).2
  obtain ⟨u,hu,hru,hut⟩ := T.rank_cut_entry_ancestor hH (T.important_spec hi).1 hm hprice
  have he := only u hu hut hru.ge
  subst u
  refine ⟨t,hi,hru,hreach,?_⟩
  intro y hy hyt
  by_contra! hbad
  obtain ⟨b,hb,hbr,hby⟩ := T.rank_cut_entry_ancestor hH hy (Nat.succ_pos m) hbad
  have hb' := only b hb (reachable_trans hby hyt) (by omega)
  subst b
  omega

/-- One block, including its lower representative and the low-rank
condition on all predecessors of that representative. -/
theorem physical_block (hH : H ⊆ candidates T.G) {x : V}
    (hx : (s,x) ∈ T.important) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (hr : j+k ≤ T.distance H s x + 1) :
    ∃ u t, (s,u) ∈ T.important ∧ T.distance H s u = j ∧ Reachable T.G t x ∧
      (∀ y, Reachable T.G s y → Reachable T.G y u → T.distance H s y < j+k) ∧
      ∃ B : Finset V, B.card = k ∧ B ⊆ T.incoming H s t k ∧
        ∀ b ∈ B, Reachable T.G u b := by
  classical
  obtain ⟨t,hti,htr,htx,hbelow⟩ := T.minimal_high_entry hH hx (j+k-1) (by omega) (by omega)
  obtain ⟨p,hp,hm⟩ := T.distance_spec H (T.important_spec hti).1
  have levels (l : Fin k) : ∃ i, i ≤ p.length ∧ T.count (p.take i) = j+l.val ∧
      (s,p.getVert i) ∈ T.important := T.exists_entry_level hH p hp _ (by omega) (by omega)
  choose f hf using levels
  let b := fun l => p.getVert (f l)
  let o : Fin k := ⟨0,hk⟩
  have rank (l : Fin k) : T.distance H s (b l) = j+l.val :=
    (T.minimum_take hH p hp hm _).symm.trans (hf l).2.1
  have hi : Function.Injective b := by
    intro l r h
    have he := congrArg (T.distance H s) h
    rw [rank,rank] at he
    exact Fin.ext (by omega)
  have hbt (l : Fin k) : Reachable T.G (b l) t :=
    T.reachable_from_walk_start hH (p.drop (f l)) (allowed_subwalk hp (p.isSubwalk_drop _))
      (p.drop (f l)).end_mem_support
  refine ⟨b o,t,(hf o).2.2,rank o,htx,?_,univ.image b,
    by simp [Finset.card_image_of_injective _ hi],?_,?_⟩
  · intro y hy hyu
    have h := hbelow y hy (reachable_trans hyu (hbt o))
    omega
  · intro a ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
    have hsb := (T.important_spec (hf l).2.2).1
    refine T.mem_incoming.mpr ⟨hsb,hbt l,?_⟩
    have hs := allowed_subwalk hp (p.isSubwalk_drop (f l))
    have hd := T.distance_le_walk H (hbt l) _ (T.allowed_rebase hH hsb _ hs)
    obtain ⟨c,hc⟩ := T.important_covered (hf l).2.2
    have hct := T.count_append_exact hH (p.take (f l)) (p.drop (f l))
      (by simpa only [Walk.append_take_drop_eq] using hp)
    rw [Walk.append_take_drop_eq,hc,Option.toFinset_some,Finset.card_singleton,(hf l).2.1,hm] at hct
    omega
  · intro a ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
    have hle : f o ≤ f l := by
      by_contra! hlt
      have h := T.count_take_mono p hlt.le
      rw [(hf l).2.1,(hf o).2.1] at h
      have he : l = o := Fin.ext (by dsimp [o] at *; omega)
      exact hlt.ne (congrArg f he)
    exact (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      (reachable_segment (allowed_mono (fun _ _ h => h.1) hp) hle)

def Net (H : Finset (V × V)) (s z : V) (j k : ℕ) (S : Finset V) : Prop :=
  (∀ u ∈ S, (s,u) ∈ T.important ∧ T.distance H s u = j ∧ Reachable T.G u z ∧
    ∀ y, Reachable T.G s y → Reachable T.G y u → T.distance H s y < j+k) ∧
  ∀ x, (s,x) ∈ T.important → Reachable T.G x z → j+k ≤ T.distance H s x + 1 →
    ∃ u ∈ S, Reachable T.G u x

theorem small_net (hH : H ⊆ candidates T.G) (pay : T.Pays H s a z δ g)
    (hza : Reachable T.G z a) (F C j : ℕ) (hd : 0 < δ) (hf : 1 ≤ F) (hj : 0 < j)
    (hg : g < F*δ^3) (hW : (T.incoming H s a (64*F*δ)).card ≤ C*δ) :
    ∃ S : Finset V, S.card ≤ C ∧ T.Net H s z j (32*δ) S := by
  let P := fun u => (s,u) ∈ T.important ∧ T.distance H s u = j ∧ Reachable T.G u z ∧
    ∀ y, Reachable T.G s y → Reachable T.G y u → T.distance H s y < j+32*δ
  let Q := fun x => (s,x) ∈ T.important ∧ Reachable T.G x z ∧ j+32*δ ≤ T.distance H s x + 1
  let W := T.incoming H s a (64*F*δ)
  obtain ⟨S,hS,hP,hQ⟩ := T.pack_representatives P Q δ hd W (by
    rintro x ⟨hx,hxz,hr⟩
    obtain ⟨u,t,hu,hru,htx,hlow,B,hB,hsub,hreach⟩ := T.physical_block hH hx j (32*δ)
      hj (by omega) hr
    have htz := reachable_trans htx hxz
    have hmiss : (B \ W).card < δ := T.block_capture hza pay F hf hg htz B hsub
    have hm := Finset.card_sdiff_add_card_inter B W
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hut := reachable_trans (hreach _ hb) (T.mem_incoming.mp (hsub hb)).2.1
    refine ⟨u,⟨hu,hru,reachable_trans hut htz,hlow⟩,B ∩ W,Finset.inter_subset_right,by omega,?_⟩
    intro y hy
    have h := (Finset.mem_inter.mp hy).1
    exact ⟨hreach _ h,reachable_trans (T.mem_incoming.mp (hsub h)).2.1 htx⟩)
  exact ⟨S,Nat.le_of_mul_le_mul_right (hS.trans hW) hd,hP,fun x hx hz hr => hQ x ⟨hx,hz,hr⟩⟩
end GreedyShortcuts.ChainDistance.Context
