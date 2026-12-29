import GreedyShortcuts.ChainStableRectangle

/-! Guard descent can use the depth of the original late-entry relation.
Large entry cones with few nested conflicts still give large saving rectangles. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem lateEntry_acyclic (s : V) : Acyclic (T.LateEntry s) := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  intro a b hab hba
  have lift {u v : V} (h : Reachable (T.LateEntry s) u v) : Reachable T.G u v := by
    obtain ⟨p,hp⟩ := h
    exact reachable_of_lift (fun _ _ => T.lateEntry_reachable) p hp
  exact (acyclic_iff_reachable_antisymm T.G).mp T.acyclic a b
    (lift hab) (lift hba)

omit [Fintype I] [DecidableEq I] in
private noncomputable def endingLengths (R : V → V → Prop) (t : V) : Finset ℕ := by
  classical
  exact (range (Fintype.card V)).filter (fun k =>
    ∃ z, ∃ p : DWalk z t, Allowed R p ∧ p.length = k)

omit [Fintype I] [DecidableEq I] in
private theorem mem_endingLengths (R : V → V → Prop) (hR : Acyclic R) (t : V) (k : ℕ) :
    k ∈ endingLengths R t ↔ ∃ z, ∃ p : DWalk z t, Allowed R p ∧ p.length = k := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨z,p,hp,rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((allowed_isPath hR p hp).length_lt),z,p,hp,rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- On an acyclic relation, the greatest length of a walk ending at `t`. -/
noncomputable def endingDepth (R : V → V → Prop) (t : V) : ℕ := (endingLengths R t).sup id

omit [Fintype I] [DecidableEq I] in
theorem endingDepth_attained {R : V → V → Prop} (hR : Acyclic R) (t : V) :
    ∃ z, ∃ p : DWalk z t, Allowed R p ∧ p.length = endingDepth R t := by
  have hn : (endingLengths R t).Nonempty := ⟨0,(mem_endingLengths R hR t 0).mpr
    ⟨t,.nil,allowed_nil _ _,rfl⟩⟩
  have hm := Finset.sup_mem_of_nonempty (f := id) hn
  exact (mem_endingLengths R hR t _).mp
    (by simpa only [endingDepth, Set.image_id, Finset.mem_coe] using hm)

omit [Fintype I] [DecidableEq I] in
theorem length_le_endingDepth {R : V → V → Prop} (hR : Acyclic R) {z t : V}
    (p : DWalk z t) (hp : Allowed R p) : p.length ≤ endingDepth R t :=
  Finset.le_sup (f := id) ((mem_endingLengths R hR t _).mpr ⟨z,p,hp,rfl⟩)

omit [Fintype I] [DecidableEq I] in
theorem endingDepth_mono {R Q : V → V → Prop} (hR : Acyclic R) (hQ : Acyclic Q)
    (hRQ : ∀ a b, R a b → Q a b) (t : V) : endingDepth R t ≤ endingDepth Q t := by
  obtain ⟨z,p,hp,hlen⟩ := endingDepth_attained hR t
  exact hlen ▸ length_le_endingDepth hQ p (allowed_mono hRQ hp)

omit [Fintype I] [DecidableEq I] in
theorem endingDepth_lt {R : V → V → Prop} (hR : Acyclic R) {z t : V}
    (hne : z ≠ t) (hzt : R z t) : endingDepth R z < endingDepth R t := by
  obtain ⟨u,p,hp,hlen⟩ := endingDepth_attained hR z
  have ha : (⊤ : SimpleGraph V).Adj z t := by simpa using hne
  let q : DWalk z t := .cons ha .nil
  have hq : Allowed R q := (allowed_cons _ _ _).mpr ⟨hzt,allowed_nil _ _⟩
  have hh := length_le_endingDepth hR (p.append q) ((allowed_append _ _ _).mpr ⟨hp,hq⟩)
  simpa only [Walk.length_append, hlen, q, Walk.length_cons, Walk.length_nil, Nat.zero_add,
    Nat.succ_le_iff] using hh

/-- The maximum number of late-entry arcs on a directed walk ending at `t`.
This rank uses only original reachability and the supplied chain cover. -/
noncomputable def lateEntryDepth (s t : V) : ℕ := endingDepth (T.LateEntry s) t

theorem lateEntryDepth_attained (s t : V) :
    ∃ z, ∃ p : DWalk z t, Allowed (T.LateEntry s) p ∧ p.length = T.lateEntryDepth s t :=
  endingDepth_attained (T.lateEntry_acyclic s) t

theorem lateEntry_walk_length_le {s z t : V} (p : DWalk z t) (hp : Allowed (T.LateEntry s) p) :
    p.length ≤ T.lateEntryDepth s t :=
  length_le_endingDepth (T.lateEntry_acyclic s) p hp

theorem lateEntryDepth_lt {s z t : V} (hzt : T.LateEntry s z t) :
    T.lateEntryDepth s z < T.lateEntryDepth s t :=
  endingDepth_lt (T.lateEntry_acyclic s) (T.lateEntry_ne hzt) hzt

theorem lateEntryDepth_eq_zero_iff (s t : V) : T.lateEntryDepth s t = 0 ↔ ∀ z, ¬T.LateEntry s z t := by
  constructor
  · intro hz z h
    have hlt := T.lateEntryDepth_lt h
    omega
  · intro h
    have hempty : ∀ u (p : DWalk u t), Allowed (T.LateEntry s) p → p.length = 0 := by
      intro u p
      induction p with
      | nil => simp
      | @cons u v _ ha p ih =>
        intro hp
        have hc := (allowed_cons _ ha p).mp hp
        have hnil := ih h hc.2
        cases p with
        | nil => exact (h u hc.1).elim
        | cons _ _ => simp at hnil
    obtain ⟨u,p,hp,hlen⟩ := T.lateEntryDepth_attained s t
    exact hlen.symm.trans (hempty u p hp)

theorem lateEntryDepth_zero_of_chain_length_le_one (s t : V)
    (hone : ∀ c, (T.chains c).length ≤ 1) : T.lateEntryDepth s t = 0 := by
  apply (T.lateEntryDepth_eq_zero_iff s t).mpr
  rintro z ⟨hz,_,b,_,_,_,_,_,hzb,he,_⟩
  obtain ⟨c,hc⟩ := T.important_covered hz
  have hzb' : {z,b} ⊆ (T.chains c).support := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact mem_of_label T.chains hc
    · obtain rfl := Finset.mem_singleton.mp hv
      exact mem_of_label T.chains (he.symm.trans hc)
  have hcard := Finset.card_le_card hzb'
  rw [Finset.card_insert_of_notMem (by simpa using hzb), Finset.card_singleton, ChainUnion.Chain.support_card] at hcard
  exact (by decide : ¬2 ≤ 1) (hcard.trans (hone c))

theorem exists_stable_target_by_rank {H : Finset (V × V)}
    {s t : V} (hst : (s,t) ∈ T.important) (L A k : ℕ) (hk : 0 < k)
    (hscale : 16*(A+1)*k ≤ L) (hdist : L ≤ T.distance H s t)
    (rank : V → ℕ) (bad : V → Prop) (hdepth : rank t ≤ A)
    (hstep : ∀ v, 6*k ≤ T.distance H s v → bad v →
      ∃ z, (s,z) ∈ T.important ∧ Reachable T.G z v ∧ rank z < rank v ∧
        T.distance H s v ≤ T.distance H s z+5*k) :
    ∃ z, (s,z) ∈ T.important ∧ Reachable T.G z t ∧
      L ≤ 2*T.distance H s z ∧ ¬bad z := by
  classical
  have hnum : 2*(5*k*A) ≤ L := by nlinarith
  have hsmall : 12*k ≤ L := by nlinarith
  have hfind : ∀ d z, rank z = d → (s,z) ∈ T.important → Reachable T.G z t →
      L+5*k*rank z ≤ T.distance H s z+5*k*A →
      ∃ y, (s,y) ∈ T.important ∧ Reachable T.G y t ∧
        L ≤ 2*T.distance H s y ∧ ¬bad y := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro z hd hz hr hp
      have hhigh : L ≤ 2*T.distance H s z := by nlinarith
      by_cases hbad : bad z
      · obtain ⟨y,hy,hyz,hlt,hloss⟩ := hstep z (by omega) hbad
        have hm := Nat.mul_le_mul_left (5*k) (Nat.succ_le_iff.mpr hlt)
        exact ih _ (hlt.trans_eq hd) y rfl hy (reachable_trans hyz hr) (by nlinarith)
      · exact ⟨z,hz,hr,hhigh,hbad⟩
  exact hfind _ t rfl hst (reachable_refl _ _) (Nat.add_le_add hdist (Nat.mul_le_mul_left _ hdepth))

/-- Each guard decreases the depth by one or more and loses at most `5*k`
in normalized distance. The initial budget keeps a stable path long enough. -/
theorem exists_stable_window_target_of_depth {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A k : ℕ) (hk : 0 < k)
    (hscale : 16*(A+1)*k ≤ L) (hdist : L ≤ T.distance H s t) (hdepth : T.lateEntryDepth s t ≤ A) :
    ∃ z, (s,z) ∈ T.important ∧ Reachable T.G z t ∧
      L ≤ 2*T.distance H s z ∧ ¬T.BadEndWindow H s z k := by
  apply T.exists_stable_target_by_rank hst L A k hk hscale hdist (T.lateEntryDepth s)
    (fun z => T.BadEndWindow H s z k) hdepth
  intro v hlarge hbad
  obtain ⟨z,hz,_,hloss⟩ := T.badEndWindow_late_entry hH hlarge hbad
  exact ⟨z,hz.1,T.lateEntry_reachable hz,T.lateEntryDepth_lt hz,hloss⟩

theorem exists_window_drop_of_depth {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A k : ℕ) (hk : 0 < k)
    (hscale : 16*(A+1)*k ≤ L) (hdist : L ≤ T.distance H s t) (hdepth : T.lateEntryDepth s t ≤ A) :
    ∃ e ∈ candidates T.G, 2*k^3 ≤ T.potential H - T.potential (insert e H) := by
  obtain ⟨z,hz,_,hlong,hgood⟩ := T.exists_stable_window_target_of_depth hH hst L A k hk hscale hdist hdepth
  obtain ⟨p,hp,hmin⟩ := T.distance_spec H (T.important_spec hz).1
  have hs : 16*k ≤ L := by nlinarith
  exact T.stable_path_rectangle hH p hp hmin k hk (by omega) hgood

theorem exists_cubic_drop_of_window {H : Finset (V × V)}
    {s t : V} (hst : (s,t) ∈ T.important) (L A : ℕ) (hL : 3 ≤ L) (hdist : L ≤ T.distance H s t)
    (hwindow : ∀ k, 0 < k → 16*(A+1)*k ≤ L →
      ∃ e ∈ candidates T.G, 2*k^3 ≤ T.potential H - T.potential (insert e H)) :
    ∃ e ∈ candidates T.G, L^3 ≤ 16384*(A+1)^3*(T.potential H - T.potential (insert e H)) := by
  by_cases hscale : 16*(A+1) ≤ L
  · let q := 16*(A+1)
    let k := L/q
    have hq : 0 < q := by dsimp [q]; positivity
    have hk : 0 < k := Nat.div_pos hscale hq
    have hmul : q*k ≤ L := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self L q
    obtain ⟨e,he,hdrop⟩ := hwindow k hk hmul
    have hrem := Nat.mod_lt L hq
    have hdiv := Nat.mod_add_div L q
    have hle : L ≤ 2*q*k := by
      change L%q+q*k=L at hdiv
      nlinarith [Nat.mul_le_mul_left q (show 1 ≤ k by omega)]
    refine ⟨e,he,?_⟩
    calc
      _ ≤ (2*q*k)^3 := Nat.pow_le_pow_left hle 3
      _ = (16384*(A+1)^3)*(2*k^3) := by dsimp [q]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdrop
  · obtain ⟨e,he,hg⟩ := T.progress 2 le_rfl H (fun h => by
      have hh : T.distance H s t ≤ 2 := h (s,t) hst
      omega)
    have hdrop : 1 ≤ T.potential H - T.potential (insert e H) := Nat.sub_pos_of_lt hg
    refine ⟨e,he,?_⟩
    calc
      _ ≤ (16*(A+1))^3 := Nat.pow_le_pow_left (by omega) 3
      _ = 4096*(A+1)^3 := by ring
      _ ≤ 16384*(A+1)^3 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hdrop

theorem exists_cubic_drop_of_depth {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A : ℕ) (hL : 3 ≤ L)
    (hdist : L ≤ T.distance H s t) (hdepth : T.lateEntryDepth s t ≤ A) :
    ∃ e ∈ candidates T.G, L^3 ≤ 16384*(A+1)^3*(T.potential H - T.potential (insert e H)) :=
  T.exists_cubic_drop_of_window hst L A hL hdist
    (fun k hk hscale => T.exists_window_drop_of_depth hH hst L A k hk hscale hdist hdepth)

end GreedyShortcuts.ChainDistance.Context
