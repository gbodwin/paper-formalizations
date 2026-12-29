import OpponentIndifference.Global
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System

variable {R : System} {P a b x y z : ℝ}

theorem Close.flip (h : R.Close P x y) : R.Close P y x := by
  unfold Close
  rw [R.sym y x]
  constructor <;> linarith [h.1,h.2]

theorem reflClose (R : System) (p : 0 < P) (x : ℝ) : R.Close P x x := by
  simp [Close,p]

theorem box (h : -P < R.d a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    R.Close P x y := by
  have low {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : -P < R.d u v :=
    (h.trans_le (R.inc b hu.1)).trans_le (R.dec u hv.2)
  exact ⟨low hx hy,by linarith [low hy hx,R.sym x y]⟩

theorem widen (h : -P < R.d a b) :
    ∃ u v, u < a ∧ b < v ∧ -P < R.d u v := by
  have c : Continuous (fun t : ℝ => R.d (a-t) (b+t)) :=
    R.dc.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.add continuous_id))
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), -P < R.d (a-t) (b+t) :=
    continuousAt_const.eventually_lt c.continuousAt (by simpa using h)
  obtain ⟨t,ht,h'⟩ := (e.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨a-t,b+t,sub_lt_self _ h',lt_add_of_pos_right _ h',ht⟩

theorem cover (R : System) (p : 0 < P) (x : ℝ) :
    ∃ u v, x ∈ Ioo u v ∧ -P < R.d u v := by
  obtain ⟨u,v,a,b,c⟩ := widen (R.reflClose p x).1
  exact ⟨u,v,⟨a,b⟩,c⟩

theorem lemma10 (p : 0 < P) (h : R.LocalOI P) (x : ℝ) :
    ∃ u v, x ∈ Ioo u v ∧ R.OI (Ioo u v) := by
  obtain ⟨u,v,m,t⟩ := R.cover p x
  exact ⟨u,v,m,h _ _ (m.1.trans m.2) t⟩

theorem LocalS.oi (h : R.LocalS P) : R.LocalOI P :=
  fun _ _ e t => (h _ _ e t).oi

theorem POI.localOI (h : R.POI P) : R.LocalOI P := by
  obtain ⟨g,hg⟩ := h
  exact fun _ _ _ h => ⟨g,fun x hx u hu y hy =>
    hg x u y (box h (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy))
      (box h (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hy))⟩

theorem PS.localS (h : R.PS P) : R.LocalS P := by
  obtain ⟨g,hg⟩ := h
  exact fun _ _ _ h => ⟨g,fun x hx u hu y hy δ hv =>
    hg x u y δ (box h (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy))
      (box h (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv))⟩

/-- Every finite set of pairwise close points lies strictly inside one admissible interval. -/
theorem envelope {s : Finset ℝ} (hs : s.Nonempty)
    (h : ∀ x ∈ s, ∀ y ∈ s, R.Close P x y) :
    ∃ a b, a < b ∧ -P < R.d a b ∧ ∀ t ∈ s, t ∈ Ioo a b := by
  obtain ⟨a,b,ha,hb,hc⟩ := widen (h _ (s.min'_mem hs) _ (s.max'_mem hs)).1
  exact ⟨a,b,ha.trans ((s.min'_le _ (s.max'_mem hs)).trans_lt hb),hc,
    fun t ht => ⟨ha.trans_le (s.min'_le t ht),(s.le_max' t ht).trans_lt hb⟩⟩

theorem triple (p : 0 < P) (a : R.Close P x y) (b : R.Close P x z) (c : R.Close P y z) :
    ∃ u v, u < v ∧ -P < R.d u v ∧ x ∈ Ioo u v ∧ y ∈ Ioo u v ∧ z ∈ Ioo u v := by
  obtain ⟨u,v,uv,h,t⟩ := envelope (R := R) (P := P) (s := {x,y,z}) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) <;>
      first | assumption | exact R.reflClose p _ | exact a.flip | exact b.flip | exact c.flip)
  exact ⟨u,v,uv,h,t x (by simp), t y (by simp), t z (by simp)⟩

/-- Subdivide a compact segment using the open cover by admissible intervals. -/
theorem chain (R : System) (p : 0 < P) {Q : ℝ → ℝ → Prop}
    (small : ∀ a b, a ≤ b → R.Close P a b → Q a b)
    (join : ∀ a b c, a ≤ b → b ≤ c → Q a b → Q b c → Q a c)
    (hab : a ≤ b) : Q a b := by
  choose u v hv ht using R.cover p
  let U (x : ℝ) : Set (Icc a b) := Subtype.val ⁻¹' Ioo (u x) (v x)
  obtain ⟨t,ha,hm,⟨m,hb⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab (c := U)
    (fun _ => isOpen_Ioo.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x.val,hv x.val⟩)
  have q (n : ℕ) : Q a (t n) := by
    induction n with
    | zero => rw [ha]; exact small _ _ le_rfl (R.reflClose p _)
    | succ n ih =>
      obtain ⟨i,hi⟩ := hc n
      have e := hm (Nat.le_succ n)
      have l : (t n).val ∈ Ioo (u i) (v i) := hi (left_mem_Icc.mpr e)
      have r : (t (n+1)).val ∈ Ioo (u i) (v i) := hi (right_mem_Icc.mpr e)
      exact join _ _ _ (t n).property.1 e ih (small _ _ e
        (box (ht i) (Ioo_subset_Icc_self l) (Ioo_subset_Icc_self r)))
  simpa only [hb m le_rfl] using q m
end OpponentIndifference.System
