import GreedyShortcuts.ChainRankPopulationHalving

/- Cheap incoming rows for one original root and one legal state. -/
namespace GreedyShortcuts.ChainDistance.Context
open Finset SimpleGraph DirectedPaths ChainFirst CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

noncomputable def incoming (H : Finset (V × V)) (s v : V) (R : ℕ) : Finset V := by
  classical
  exact univ.filter fun y => Reachable T.G s y ∧ Reachable T.G y v ∧ T.distance H y v ≤ R

theorem mem_incoming {H : Finset (V × V)} {s v y : V} {R : ℕ} :
    y ∈ T.incoming H s v R ↔ Reachable T.G s y ∧ Reachable T.G y v ∧ T.distance H y v ≤ R := by
  classical
  simp [incoming]

def RawCap (H : Finset (V × V)) (g : ℕ) : Prop :=
  ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) ≤ g

def Pays (H : Finset (V × V)) (s v a : V) (δ g : ℕ) : Prop :=
  ∀ b, Reachable T.G b a → ∀ Y : Finset V,
    (∀ y ∈ Y, Reachable T.G s y ∧ Reachable T.G y b) →
    δ * (∑ y ∈ Y, (T.distance H y v - T.distance H y b - δ)) ≤ g

variable {H : Finset (V × V)} {s v a : V} {δ g : ℕ}

theorem pays_predecessor (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hv : (s,v) ∈ T.important) (hd : 0 < δ) (hr : δ < T.distance H s v) :
    ∃ a, (s,a) ∈ T.important ∧ T.distance H s a + δ = T.distance H s v ∧
      Reachable T.G a v ∧ T.Pays H s v a δ g := by
  obtain ⟨p,hp,hm⟩ := T.distance_spec H (T.important_spec hv).1
  obtain ⟨i,_,hi,he⟩ := T.exists_entry_level hH p hp (T.distance H s v-δ) (by omega) (by omega)
  refine ⟨p.getVert i, he, ?_, ?_, ?_⟩
  · have heq := T.minimum_take hH p hp hm i
    omega
  · exact T.reachable_from_walk_start hH (p.drop i)
      (allowed_subwalk hp (p.isSubwalk_drop i)) (p.drop i).end_mem_support
  · intro b hb Y hY
    obtain ⟨x,hx,hgain⟩ := T.shared_suffix_margin hH p hp hm i hb δ hd (by omega) Y hY
    exact hgain.trans (hc _ hx)

theorem pays_count (pay : T.Pays H s v a δ g) {b : V} (hb : Reachable T.G b a)
    (Y : Finset V) (w : ℕ) (hY : ∀ y ∈ Y, Reachable T.G s y ∧ Reachable T.G y b ∧
      T.distance H y b + δ + w ≤ T.distance H y v) :
    Y.card * (δ*w) ≤ g := by
  have hsum : Y.card*w ≤ ∑ y ∈ Y, (T.distance H y v - T.distance H y b - δ) := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy => by have h := (hY y hy).2.2; omega
  rw [show Y.card*(δ*w) = δ*(Y.card*w) by ring]
  exact (Nat.mul_le_mul_left _ hsum).trans (pay b hb Y fun y hy =>
    ⟨(hY y hy).1,(hY y hy).2.1⟩)

theorem incoming_seed (hH : H ⊆ candidates T.G) (hv : (s,v) ∈ T.important)
    {k : ℕ} (hk : k ≤ T.distance H s v) : k ≤ (T.incoming H s v k).card := by
  obtain ⟨Y,hc,hY⟩ := T.nearby_pivot_rows hH (T.important_spec hv).1 k hk
  refine hc.symm.trans_le (Finset.card_le_card (fun y hy => T.mem_incoming.mpr ?_))
  exact ⟨(hY y hy).1,(hY y hy).2.1,(hY y hy).2.2.2⟩

theorem middle_rows (hH : H ⊆ candidates T.G) {y : V} (hsy : Reachable T.G s y)
    (hya : Reachable T.G y a) (R w : ℕ) (hw : 16*w ≤ R)
    (hl : R-4*w < T.distance H y a) (hh : T.distance H y a ≤ R+4*w) :
    ∃ B : Finset V, B.card = w ∧ ∀ b ∈ B,
      b ∈ T.incoming H s a (R-4*w) ∧ Reachable T.G y b ∧ T.distance H y b ≤ 9*w := by
  obtain ⟨p,hp,hm⟩ := T.distance_spec H hya
  have levels (j : Fin w) : ∃ i, i ≤ p.length ∧ T.count (p.take i) = 8*w+j.val+1 ∧
      (y,p.getVert i) ∈ T.important := T.exists_entry_level hH p hp _ (by omega) (by omega)
  choose f hf using levels
  let b := fun j => p.getVert (f j)
  have hr (j : Fin w) : T.distance H y (b j) = 8*w+j.val+1 :=
    (T.minimum_take hH p hp hm _).symm.trans (hf j).2.1
  have hi : Function.Injective b := by
    intro j k h
    have he := congrArg (T.distance H y) h
    rw [hr,hr] at he
    exact Fin.ext (by omega)
  refine ⟨univ.image b,by simp [Finset.card_image_of_injective _ hi],?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  have hyb := (T.important_spec (hf j).2.2).1
  have hs := allowed_subwalk hp (p.isSubwalk_drop (f j))
  have hba := T.reachable_from_walk_start hH (p.drop (f j)) hs (p.drop (f j)).end_mem_support
  have hd := T.distance_le_walk H hba _ (T.allowed_rebase hH hyb _ hs)
  obtain ⟨c,hc⟩ := T.important_covered (hf j).2.2
  have hct := T.count_append_exact hH (p.take (f j)) (p.drop (f j))
    (by simpa only [Walk.append_take_drop_eq] using hp)
  rw [Walk.append_take_drop_eq,hc,Option.toFinset_some,Finset.card_singleton,(hf j).2.1,hm] at hct
  refine ⟨T.mem_incoming.mpr ⟨reachable_trans hsy hyb,hba,?_⟩,hyb,?_⟩
  · dsimp only [b]; omega
  · rw [hr]; omega

/-- Count the rows on the far side of a short block, without a
shortest-path assertion for any rebased suffix. -/
theorem incoming_transfer (hH : H ⊆ candidates T.G) (pay : T.Pays H s v a δ g)
    (ha : Reachable T.G a v) (R w F U : ℕ) (hd : 0 < δ) (hdw : δ ≤ w)
    (hw : 16*w ≤ R) (hg : g ≤ F*δ^3) (hf : 1 ≤ F)
    (hU : F*δ ≤ U) (hX : (T.incoming H s v R).card ≤ U) :
    (T.incoming H s a (R+4*w)).card ≤ 4*F*U := by
  classical
  let X := T.incoming H s v R
  let B := T.incoming H s a (R-4*w)
  let Z := T.incoming H s a (R+4*w) \ (X ∪ B)
  have hpos : 0 < δ*w := Nat.mul_pos hd (hd.trans_le hdw)
  have hyv (y : V) (hya : Reachable T.G y a) (hsy : Reachable T.G s y)
      (hn : y ∉ X) : R < T.distance H y v := by
    exact lt_of_not_ge fun h => hn (T.mem_incoming.mpr ⟨hsy,reachable_trans hya ha,h⟩)
  have hsmall : (B \ X).card ≤ U := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ g := T.pays_count pay (reachable_refl _ _) _ _ (by
        intro y hy
        obtain ⟨hb,hx⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨hs,hr,hl⟩ := T.mem_incoming.mp hb
        have ht := hyv y hr hs hx
        exact ⟨hs,hr,by omega⟩)
      _ ≤ F*δ^3 := hg
      _ = F*δ*(δ*δ) := by ring
      _ ≤ U*(δ*w) := Nat.mul_le_mul hU (Nat.mul_le_mul_left _ hdw)
  have hgroup : (X ∪ B).card ≤ 2*U := by
    rw [show X ∪ B = X ∪ (B \ X) by ext y; simp]
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hX hsmall).trans_eq (by ring))
  have hB : B.card ≤ 2*U := (Finset.card_le_card Finset.subset_union_right).trans hgroup
  let P := fun y b => Reachable T.G y b ∧ T.distance H y b ≤ 9*w
  have left (y : V) (hy : y ∈ Z) : w ≤ ∑ b ∈ B, if P y b then 1 else 0 := by
    obtain ⟨hy',hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hs,hr,hh⟩ := T.mem_incoming.mp hy'
    have hl : R-4*w < T.distance H y a := lt_of_not_ge fun h =>
      hn (Finset.mem_union_right _ (T.mem_incoming.mpr ⟨hs,hr,h⟩))
    obtain ⟨A,hc,hm⟩ := T.middle_rows hH hs hr R w hw hl hh
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact hc.symm.trans_le (Finset.card_le_card fun b hb => Finset.mem_filter.mpr (hm b hb))
  have right (b : V) (hb : b ∈ B) : (∑ y ∈ Z, if P y b then 1 else 0) ≤ F*w := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ g := T.pays_count pay (T.mem_incoming.mp hb).2.1 _ _ (by
        intro y hy
        obtain ⟨hz,hreach,hcost⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy',hn⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hs,hr,_⟩ := T.mem_incoming.mp hy'
        have ht := hyv y hr hs (fun h => hn (Finset.mem_union_left _ h))
        exact ⟨hs,hreach,by omega⟩)
      _ ≤ F*δ^3 := hg
      _ = F*δ*(δ*δ) := by ring
      _ ≤ F*w*(δ*w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hdw) (Nat.mul_le_mul_left _ hdw)
  have hz : Z.card ≤ (2*U)*F := by
    apply Nat.le_of_mul_le_mul_right _ (hd.trans_le hdw)
    calc
      _ = ∑ _y ∈ Z, w := by simp
      _ ≤ ∑ y ∈ Z, ∑ b ∈ B, if P y b then 1 else 0 := Finset.sum_le_sum left
      _ = ∑ b ∈ B, ∑ y ∈ Z, if P y b then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _b ∈ B, F*w := Finset.sum_le_sum right
      _ = B.card*(F*w) := by simp
      _ ≤ (2*U)*(F*w) := Nat.mul_le_mul_right _ hB
      _ = _ := by ring
  have hsub : T.incoming H s a (R+4*w) ⊆ (X ∪ B) ∪ Z := by
    intro y hy
    by_cases h : y ∈ X ∪ B
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,h⟩)
  calc
    _ ≤ ((X ∪ B) ∪ Z).card := Finset.card_le_card hsub
    _ ≤ (X ∪ B).card + Z.card := Finset.card_union_le _ _
    _ ≤ 2*U + 2*U*F := Nat.add_le_add hgroup hz
    _ ≤ 2*U*F + 2*U*F := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hf) _
    _ = _ := by ring

/-- A low-ranked incoming set of sufficient size excludes an entire
pivot in a physical ancestor descent. -/
theorem incoming_avoidance (hH : H ⊆ candidates T.G) (hc : T.RawCap H g)
    (hv : (s,v) ∈ T.important) {u : V}
    (k : ℕ) (hk : 0 < k) (hr : 3*k < T.distance H s v)
    (hLow : ∀ y ∈ T.incoming H s u k, T.distance H s y + 3*k < T.distance H s v)
    (hMany : g < (T.incoming H s u k).card * (k*k)) :
    ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = T.distance H s v-3*k ∧
      Reachable T.G p v ∧ ¬ Reachable T.G u p := by
  by_contra! hAll
  obtain ⟨p,hp,hm⟩ := T.distance_spec H (T.important_spec hv).1
  obtain ⟨i,_,hi,he⟩ := T.exists_entry_level hH p hp (T.distance H s v-3*k)
    (by omega) (by omega)
  have hcut := hAll _ he ((T.minimum_take hH p hp hm i).symm.trans hi)
    (T.reachable_from_walk_start hH (p.drop i)
      (allowed_subwalk hp (p.isSubwalk_drop i)) (p.drop i).end_mem_support)
  have long (y : V) (hy : y ∈ T.incoming H s u k) : 3*k < T.distance H y v := by
    obtain ⟨hs,hu,_⟩ := T.mem_incoming.mp hy
    by_contra! hsht
    obtain ⟨z,hz,hzr,hzv,hno⟩ := T.rank_cut_exists_avoidance hH hs hv _ (hLow y hy)
      (fun _ => hsht)
    exact hno (reachable_trans hu (hAll _ hz hzr hzv))
  have pay : T.Pays H s v (p.getVert i) k g := by
    intro b hb Y hY
    obtain ⟨x,hx,hgain⟩ := T.shared_suffix_margin hH p hp hm i hb k hk (by omega) Y hY
    exact hgain.trans (hc _ hx)
  apply hMany.not_ge
  apply T.pays_count pay hcut
  intro y hy
  obtain ⟨_,hu,hcost⟩ := T.mem_incoming.mp hy
  have hgt := long y hy
  exact ⟨(T.mem_incoming.mp hy).1,hu,by omega⟩

/-- At most δ−1 expensive rows per block. -/
theorem block_capture (ha : Reachable T.G a v) (pay : T.Pays H s v a δ g) (F : ℕ) (hf : 1 ≤ F)
    (hg : g < F*δ^3) {b : V} (hb : Reachable T.G b a) (Y : Finset V)
    (hY : Y ⊆ T.incoming H s b (32*δ)) :
    (Y \ T.incoming H s v (64*F*δ)).card < δ := by
  by_contra! hlarge
  apply hg.not_ge
  calc
    _ = δ * (δ*(F*δ)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right (δ*(F*δ)) hlarge
    _ ≤ g := T.pays_count pay hb _ _ (by
      intro y hy
      obtain ⟨h,hnot⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hs,hyb,hd⟩ := T.mem_incoming.mp (hY h)
      have hmin : δ ≤ F*δ := Nat.le_mul_of_pos_left _ hf
      have hgt : 64*F*δ < T.distance H y v := by
        by_contra! hle
        have hp : Reachable T.G a v := by
          exact ha
        exact hnot (T.mem_incoming.mpr ⟨hs,reachable_trans hyb (reachable_trans hb hp),hle⟩)
      rw [Nat.mul_assoc] at hgt
      exact ⟨hs,hyb,by omega⟩)

end GreedyShortcuts.ChainDistance.Context
