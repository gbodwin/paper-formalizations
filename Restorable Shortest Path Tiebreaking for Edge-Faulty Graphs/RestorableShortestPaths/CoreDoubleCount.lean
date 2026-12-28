import RestorableShortestPaths.CoreWindowJobs

/-!
# Bounding the number of two-fault participants

At least one of the two keys must lie on the base path. Otherwise
stability would make the two lower paths identical to the base path.
The visibility argument puts that key in the base window and the other
key in the lower window. Either orientation and either order is counted.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H f bits : Nat} {s x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {base : Cell n} {A : State n} {S : Finset (Fin n)}

def PairIndex (ρ : Family (Fin n)) (s x : Fin n) (H : Nat) (e g : Arc (Fin n)) : Prop :=
  Window (H+1) (ρ [] s x) e ∧ Window H (ρ [e] s x) g

theorem Base.pair_index (h : Base G ρ w s base) (hg : Generates G f w ρ)
    (hn : Incoming G w net) (hf : 2 ≤ f) (hw : FamilyFits G ρ w f bits)
    (hx : allNear (two e g) (lowerRows base net s bits (stored L B) B) x (width L B) = true) :
    PairIndex ρ s x (width L B) e g ∨ PairIndex ρ s x (width L B) g e := by
  have hb : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  have hh := h.recorded hg hn (by omega) hw (stored L B) B
  have hl : width L B ≤ stored L B := by unfold stored;omega
  obtain ⟨he,hg'⟩ := hh.key hl hx
  have hJ := two_legal he hg' hf
  have hu := (h.rows hg hn (by omega) hw (stored L B) B).accurate hJ hg.rpts
  have ht := hx
  rw [(hh.mask hb e g).allNear_eq x (Nat.le_refl _)] at ht
  have h₁ : Window (width L B) (ρ [g] s x) e := hu.near hl ht (mem_two.mpr (.inl rfl))
  have h₂ : Window (width L B) (ρ [e] s x) g := hu.near hl ht (mem_two.mpr (.inr rfl))
  by_cases ha : Avoids (ρ [] s x) e
  · have hp := hg.stable [] (by simp [Valid]) (by simp;omega) e he s x ha
    rw [← hp] at h₂
    exact .inr ⟨h₂.grow (Nat.le_succ _),h₁⟩
  obtain ⟨_,hp,hw'⟩ := hh.witness hl hx (mem_two.mpr (.inl rfl))
  have hbase := (hb.hit hp.reach).shortest
  exact .inl ⟨hw'.transfer (B := 0) hp hbase hbase.walk (Nat.le_refl _) ha,h₂⟩

theorem ExactRows.double_participant (h : ExactRows G ρ w S A)
    (hg : Generates G f w ρ) (hn : Incoming G w net) (hf : 2 ≤ f)
    (hw : FamilyFits G ρ w f bits)
    (hp : id₂ n (s,e,g) ∈ participants (doubles A net bits L B) x) :
    s ∈ S ∧ (PairIndex ρ s x (width L B) e g ∨ PairIndex ρ s x (width L B) g e) := by
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (mem_present.mp hp)
  rw [doubles_id] at hd
  have ha := offset_active hd
  have hx := List.all_eq_true.mp ha _ (two e g).first_mem
  obtain ⟨_,hy⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_,hv,_⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨_,hb⟩ := row_nonempty (e := g) hv
  have hs := h.source hb
  exact ⟨hs,(h.base hs).pair_index hg hn hf hw ha⟩

noncomputable def pairNames (ρ : Family (Fin n)) (s x : Fin n) (H : Nat) :=
  (names (H+1) (ρ [] s x)).biUnion fun e =>
    let R := names H (ρ [e] s x)
    R.image (fun g => id₂ n (s,e,g)) ∪ R.image (fun g => id₂ n (s,g,e))

theorem PairIndex.mem (h : PairIndex ρ s x H e g) :
    id₂ n (s,e,g) ∈ pairNames ρ s x H ∧ id₂ n (s,g,e) ∈ pairNames ρ s x H := by
  unfold pairNames
  exact ⟨Finset.mem_biUnion.mpr ⟨e,mem_names.mpr h.1,Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨g,mem_names.mpr h.2,rfl⟩)⟩,
    Finset.mem_biUnion.mpr ⟨e,mem_names.mpr h.1,Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨g,mem_names.mpr h.2,rfl⟩)⟩⟩

theorem pairNames_size (ρ : Family (Fin n)) (s x : Fin n) (H : Nat) :
    (pairNames ρ s x H).card ≤ 8*(H+1)*H := by
  unfold pairNames
  apply Nat.le_trans (Finset.card_biUnion_le_card_mul _ _ (4*H) ?_)
  · exact (Nat.mul_le_mul_right _ (names_size _ _)).trans (le_of_eq (by ring))
  intro e _
  apply (Finset.card_union_le _ _).trans
  have hh := names_size H (ρ [e] s x)
  exact (Nat.add_le_add (Finset.card_image_le.trans hh) (Finset.card_image_le.trans hh)).trans
    (by omega)

theorem ExactRows.double_count (h : ExactRows G ρ w S A)
    (hg : Generates G f w ρ) (hn : Incoming G w net) (hf : 2 ≤ f)
    (hw : FamilyFits G ρ w f bits) (x : Fin n) :
    (participants (doubles A net bits L B) x).card ≤
      S.card*(8*(width L B+1)*width L B) := by
  let keys (s : Fin n) := pairNames ρ s x (width L B)
  have hs : participants (doubles A net bits L B) x ⊆ S.biUnion keys := by
    intro i hi
    obtain ⟨⟨s,e,g⟩,rfl⟩ := (id₂ n).surjective i
    obtain ⟨hm,hh⟩ := h.double_participant hg hn hf hw hi
    exact Finset.mem_biUnion.mpr ⟨s,hm,hh.elim (fun h => h.mem.1) (fun h => h.mem.2)⟩
  exact (Finset.card_le_card hs).trans
    (Finset.card_biUnion_le_card_mul S keys _ (fun s _ => pairNames_size _ _ _ _))

end RestorableShortestPaths.Distributed.Truncated
