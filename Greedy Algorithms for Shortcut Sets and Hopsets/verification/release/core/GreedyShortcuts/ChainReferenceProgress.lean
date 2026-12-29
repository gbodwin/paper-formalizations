import GreedyShortcuts.ChainReferenceDistance
import GreedyShortcuts.ChainWindowPositions

/-! Cubic progress for the fixed-reference potential. -/
namespace GreedyShortcuts.ChainFixedReference

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I) (P : Priorities T)

noncomputable def potential (H : Finset (V × V)) : ℕ :=
  ∑ st ∈ T.important, delta T P H st.1 st.2

private theorem rectangle_drop (H : Finset (V × V)) (e : V × V)
    (sources targets : Finset V) (saving : ℕ)
    (hpairs : ∀ s ∈ sources,∀ t ∈ targets,(s,t) ∈ T.important)
    (hsave : ∀ s ∈ sources,∀ t ∈ targets,
      saving ≤ delta T P H s t - delta T P (insert e H) s t) :
    sources.card * targets.card * saving ≤ potential T P H - potential T P (insert e H) := by
  classical
  unfold potential
  rw [← Finset.sum_tsub_distrib _ (fun st _ => delta_antitone T P st.1 st.2 (Finset.subset_insert _ _))]
  have hsub : sources ×ˢ targets ⊆ T.important := by
    intro st hst
    have h := Finset.mem_product.mp hst
    exact hpairs _ h.1 _ h.2
  calc
    _ = ∑ _st ∈ sources ×ˢ targets,saving := by simp
    _ ≤ ∑ st ∈ sources ×ˢ targets,
        (delta T P H st.1 st.2 - delta T P (insert e H) st.1 st.2) := by
      apply Finset.sum_le_sum
      intro st hst
      have h := Finset.mem_product.mp hst
      exact hsave _ h.1 _ h.2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem segments_append {s t : V} (p : DWalk s t) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ p.length) :
    (segment p i j hij).append (segment p j k hjk) = segment p i k (hij.trans hjk) := by
  apply Walk.ext_getVert_le_length
  · rw [Walk.length_append,segment_length p hij (hjk.trans hk),segment_length p hjk hk,
      segment_length p (hij.trans hjk) hk]
    omega
  · intro m hm
    rw [Walk.length_append,segment_length p hij (hjk.trans hk),segment_length p hjk hk] at hm
    rw [Walk.getVert_append,segment_length p hij (hjk.trans hk)]
    rw [segment_getVert p (hij.trans hjk) (by omega : m ≤ k-i)]
    split
    · rw [segment_getVert p hij (by omega : m ≤ j-i)]
    · rw [segment_getVert p hjk (by omega : m-(j-i) ≤ k-j)]
      congr 1
      omega

private theorem insertion_saving {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v t : V} (l : DWalk s u) (q : DWalk u v) (r : DWalk v t)
    (hp : Admissible T P H ((l.append q).append r))
    (hmin : T.count ((l.append q).append r) = delta T P H s t)
    (hentry : (u,v) ∈ T.important) (hne : u ≠ v) :
    delta T P (insert (u,v) H) s t + T.count q ≤ delta T P H s t + 2 := by
  classical
  have hreach := (T.important_spec hentry).1
  have he : (u,v) ∈ candidates T.G := (mem_candidates T.G _).mpr ⟨hne,hreach⟩
  let b : DWalk u v := .cons (by simpa using hne) .nil
  have hb : Admissible T P (insert (u,v) H) b := by
    refine ⟨?_,hreach,?_⟩
    · change Allowed (T.graph (insert (u,v) H) u) (Walk.cons _ Walk.nil)
      rw [allowed_cons]
      exact ⟨⟨Or.inr (mem_union_right _ (mem_insert_self _ _)),
        Or.inr (Or.inr (T.important_spec hentry).2)⟩,allowed_nil _ _⟩
    · intro w hw
      simp [b] at hw
      rcases hw with rfl | rfl
      · exact (reference T P _ _ hreach).start_mem_support
      · exact (reference T P _ _ hreach).end_mem_support
  have hpe := admissible_mono T P (subset_insert (u,v) H) hp
  have hnew := admissible_splice T P (insert_subset he hH) l q b r hpe hb
  have hid := splice_count T P (insert_subset he hH) l q b r hpe hb
  have hle := delta_le_count T P hnew
  have hbc : T.count b ≤ 2 := by simpa [b] using T.count_le_vertices b
  omega

/-- The same legal edge improves a square of actual fixed-reference demands. -/
theorem reference_rectangle {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (p : DWalk s t) (hp : Admissible T P H p)
    (hmin : T.count p = delta T P H s t) (k : ℕ) (hk : 0 < k)
    (hM : 2*k < T.count p) :
    ∃ e ∈ candidates T.G, k*k*(T.count p-2*k) ≤ potential T P H - potential T P (insert e H) := by
  classical
  let M := T.count p
  have hMk : k≤M := by dsimp [M];omega
  have hlevels : ∀ i : Fin M, ∃ a,a≤p.length ∧ T.count (p.take a)=i.val+1 ∧
      (s,p.getVert a) ∈ T.important := by
    intro i
    exact T.exists_entry_level hH p hp.1 (i.val+1) (by omega) (by dsimp [M] at i ⊢;omega)
  choose f hf using hlevels
  have hfcount : ∀ i,T.count (p.take (f i))=i.val+1 := fun i => (hf i).2.1
  have hmono := (T.level_positions_strictMono p M f hfcount).monotone
  let vertex : Fin M → V := fun i => p.getVert (f i)
  have hinj : Function.Injective vertex := by
    intro i j he
    have hsimp := ChainDistance.Context.allowed_isPath (T.graph_acyclic hH s) p hp.1
    have hfij := hsimp.getVert_injOn (hf i).1 (hf j).1 he
    have heq := (hfcount i).symm.trans ((congrArg (fun a => T.count (p.take a)) hfij).trans (hfcount j))
    exact Fin.ext (by omega)
  let left : Fin k → Fin M := fun i => ⟨i.val,by dsimp [M];omega⟩
  let right : Fin k → Fin M := fun i => ⟨M-k+i.val,by omega⟩
  let a : Fin M := ⟨k-1,by dsimp [M];omega⟩
  let b : Fin M := ⟨M-k,by omega⟩
  have hab : a≤b := by change k-1≤M-k;dsimp [M];omega
  have hne : vertex a≠vertex b := by
    intro he
    have hh := congrArg Fin.val (hinj he)
    change k-1=M-k at hh
    dsimp [M] at hh
    omega
  have hlegal : (vertex a,vertex b) ∈ candidates T.G :=
    T.interior_candidate hH (segment p (f a) (f b) (hmono hab))
      (allowed_subwalk hp.1 (segment_isSubwalk p _ _ (hmono hab))) hne
  have hreach : ∀ i j : Fin M,i≤j → Reachable T.G (vertex i) (vertex j) := by
    intro i j hij
    exact (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      (reachable_segment (allowed_mono (fun _ _ h => h.1) hp.1) (hmono hij))
  have hsource : ∀ i : Fin M,Reachable T.G s (vertex i) := by
    intro i
    exact (T.important_spec (hf i).2.2).1
  have hpairs : ∀ i j : Fin k,(vertex (left i),vertex (right j)) ∈ T.important := by
    intro i j
    apply T.important_inherits (hf (right j)).2.2 (hsource (left i))
    apply hreach
    change i.val≤M-k+j.val
    dsimp [M]
    omega
  have hsaving : ∀ i j : Fin k, M-2*k ≤ delta T P H (vertex (left i)) (vertex (right j)) -
      delta T P (insert (vertex a,vertex b) H) (vertex (left i)) (vertex (right j)) := by
    intro i j
    have hia : left i ≤ a := by change i.val ≤ k-1; omega
    have hbj : b ≤ right j := by change M-k ≤ M-k+j.val; omega
    let l := segment p (f (left i)) (f a) (hmono hia)
    let q := segment p (f a) (f b) (hmono hab)
    let r := segment p (f b) (f (right j)) (hmono hbj)
    have hdecomp : ((l.append q).append r) =
        segment p (f (left i)) (f (right j)) (hmono (hia.trans (hab.trans hbj))) := by
      dsimp [l,q,r]
      rw [segments_append p (hmono hia) (hmono hab) (hf b).1,
        segments_append p ((hmono hia).trans (hmono hab)) (hmono hbj) (hf (right j)).1]
    have hsub : ((l.append q).append r).IsSubwalk p := by
      rw [hdecomp]
      exact segment_isSubwalk p _ _ _
    have hqentry := T.important_inherits (hf b).2.2 (hsource a) (hreach a b hab)
    have hsave := insertion_saving T P hH l q r (admissible_subwalk T P hH hp hsub)
      (delta_subwalk_min T P hH hp hmin hsub) hqentry hne
    have hac : label T.chains (p.getVert (f a)) ≠ none := by
      obtain ⟨c,hc⟩ := T.important_covered (hf a).2.2
      simp [hc]
    have hcount := T.count_segment_exact hH p hp.1 (hmono hab) hac
    rw [hfcount,hfcount] at hcount
    change T.count q+(k-1+1)=(M-k+1)+1 at hcount
    change delta T P (insert (vertex a,vertex b) H) (vertex (left i)) (vertex (right j)) +
      T.count q ≤ delta T P H (vertex (left i)) (vertex (right j)) + 2 at hsave
    omega
  let sources := Finset.univ.image (fun i : Fin k => vertex (left i))
  let targets := Finset.univ.image (fun i : Fin k => vertex (right i))
  have hleftinj : Function.Injective (fun i : Fin k => vertex (left i)) := by
    intro i j he
    have hh := congrArg Fin.val (hinj he)
    exact Fin.ext hh
  have hrightinj : Function.Injective (fun i : Fin k => vertex (right i)) := by
    intro i j he
    have hh := congrArg Fin.val (hinj he)
    apply Fin.ext
    change M-k+i.val=M-k+j.val at hh
    omega
  have hsc : sources.card=k := by simp only [sources,Finset.card_image_of_injective _ hleftinj,Finset.card_univ,Fintype.card_fin]
  have htc : targets.card=k := by simp only [targets,Finset.card_image_of_injective _ hrightinj,Finset.card_univ,Fintype.card_fin]
  have hdrop := rectangle_drop T P H (vertex a,vertex b) sources targets (M-2*k)
    (by intro u hu v hv;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv;exact hpairs i j)
    (by intro u hu v hv;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv;exact hsaving i j)
  rw [hsc,htc] at hdrop
  refine ⟨(vertex a,vertex b),hlegal,?_⟩
  exact hdrop

/-- The maximum distance supplies cubic raw-potential decrease. -/
theorem cubic_drop {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hr : Reachable T.G s t) (hM : 4 ≤ delta T P H s t) :
    ∃ e ∈ candidates T.G, delta T P H s t ^ 3 ≤
      128 * (potential T P H - potential T P (insert e H)) := by
  obtain ⟨p,hp,hmin⟩ := delta_spec T P H hr
  let M := delta T P H s t
  let k := M / 4
  have hk : 0 < k := by dsimp [k,M]; omega
  have hsize : 2*k < T.count p := by rw [hmin]; dsimp [k,M]; omega
  obtain ⟨e,he,hdrop⟩ := reference_rectangle T P hH p hp hmin k hk hsize
  rw [hmin] at hdrop
  have h8 : M ≤ 8*k := by dsimp [k,M] at *; omega
  have h2 : M ≤ 2*(M-2*k) := by dsimp [k,M]; omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul h8 h8) h2
  refine ⟨e,he,?_⟩
  change M ^ 3 ≤ _
  calc
    M^3 ≤ (8*k)*(8*k)*(2*(M-2*k)) := by simpa [pow_succ,pow_zero] using hprod
    _ = 128*(k*k*(M-2*k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 128 hdrop

/-- The estimate holds for every argmin of the next potential. -/
theorem maximizing_cubic_drop {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hr : Reachable T.G s t) (hM : 4 ≤ delta T P H s t)
    (e : V × V)
    (hbest : ∀ x ∈ candidates T.G, potential T P (insert e H) ≤ potential T P (insert x H)) :
    delta T P H s t ^ 3 ≤ 128*(potential T P H - potential T P (insert e H)) := by
  obtain ⟨x,hx,hgain⟩ := cubic_drop T P hH hr hM
  exact hgain.trans (Nat.mul_le_mul_left 128
    (Nat.sub_le_sub_left (hbest x hx) (potential T P H)))

end GreedyShortcuts.ChainFixedReference
