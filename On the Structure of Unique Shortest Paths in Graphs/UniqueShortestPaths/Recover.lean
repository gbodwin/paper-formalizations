import UniqueShortestPaths.ReadPaths

/-! Interpret the constructed polygon witnesses in the same
geometric domain used for arbitrary disk attachments. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar
open scoped Classical unitInterval
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F G : J → C(Disk,X)} {P Q : J → Path V}

theorem Skeleton.weak_of_finite [Finite V] [Finite E] [T2Space X] (s : Skeleton V E X) :
    s.Weak := by
  intro C hc h
  have he : C = (C ∩ range s.vertex) ∪ ⋃ e, s.edge e '' (s.edge e ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      rcases hc hx with hv|hE
      · exact .inl ⟨hx,hv⟩
      obtain ⟨e,r,_,rfl⟩ := mem_iUnion.mp hE
      exact .inr (mem_iUnion.mpr ⟨e,r,hx,rfl⟩)
    rintro (hv|hE)
    · exact hv.1
    obtain ⟨e,r,hr,rfl⟩ := mem_iUnion.mp hE
    exact hr
  rw [he]
  exact ((finite_range _).subset inter_subset_right).isClosed.union
    (isClosed_iUnion_of_finite fun e => (s.edge e).continuous.isClosedMap _ (h e))

namespace Traces
variable (a : Traces s P F)

include a in
theorem rim_graph (i : J) (z : Disk) (hz : ‖z.val‖ = 1) :
    F i z ∈ range s.vertex ∪ s.ordinary := by
  obtain ⟨d,t,r,rfl,rfl⟩ := a.cover i z hz
  rcases (show 0 ≤ r from unitInterval.nonneg').eq_or_lt with hr|hr
  · subst r
    exact .inl ⟨_,(a.corner d t).symm⟩
  exact .inr (mem_iUnion.mpr ⟨a.name d,a.interior d t r hr⟩)

theorem hit (d : Dart P) : ∃ z, F (visit P d) z ∈ s.edge (a.name d) '' innerSeg :=
  ⟨_,a.interior d false 1 zero_lt_one⟩

theorem hit_close (i : J) : ∃ z, F i z ∈ s.edge (a.name (.inl i)) '' innerSeg := by
  simpa only [visit,foot_close] using a.hit (.inl i)

end Traces

namespace Cellulation
variable (q : Cellulation P Q E X)

def asDecomposition (h : q.CornersUsed) : Decomposition J V E X where
  compact := q.compact
  connected := q.connected
  hausdorff := q.hausdorff
  countable := q.countable
  plane := q.plane
  s := q.graph
  F := q.F
  G := q.G
  cells := q.cells
  graphWeak := by
    let _ := q.hausdorff
    let _ := (q.finite_cells h).2.1
    let _ := (q.finite_cells h).2.2
    exact q.graph.weak_of_finite
  faceWeak := q.weak.weak
  colors := q.colors
  grays := q.grays
  leftRim := q.left.rim_graph
  rightRim := q.right.rim_graph
  sides := q.local_sides
  close i := q.left.name (.inl i)
  colorful := q.left.hit_close
  gray i := by rw [q.closing];exact q.right.hit_close i

end Cellulation

namespace Traces
variable (a : Traces s P F) [T2Space X] [Finite J]

theorem slots (hf : Attached s F) (i : J) :
    ∃ k : Fin ((P i).sides.length + 1) ≃ OnFace s F i,
      ∀ j, (k j).val = a.name ((foot P).symm ⟨i,j⟩) := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  have hb := (a.reading (fun e i z h => hf.off i z (.inr
    (mem_iUnion.mpr ⟨e,signed false 1,(inner_signed _ _).mpr zero_lt_one,h.symm⟩)))).bijective
    hf.interiors (fun e => hf.side e _ ((inner_signed false 1).mpr zero_lt_one))
  let W (j : Fin ((P i).sides.length+1)) := (foot P).symm ⟨i,j⟩
  have hi (j) : visit P (W j) = i := by simp [visit,W]
  let k : Fin ((P i).sides.length + 1) → OnFace s F i :=
    fun j => ⟨a.name (W j),by simpa only [hi] using a.hit (W j)⟩
  refine ⟨Equiv.ofBijective k ⟨?_,?_⟩,fun _ => rfl⟩
  · intro j l he
    have eq : W j = W l := hb.1 (congrArg Subtype.val he)
    exact eq_of_heq (Sigma.mk.inj ((foot P).symm.injective eq)).2
  rintro ⟨e,he⟩
  obtain ⟨d,rfl⟩ := hb.2 e
  have hv := (hf.interiors.unique_face (s := s) _ (hf.side (a.name d))).unique (a.hit d) he
  obtain ⟨⟨l,j⟩,rfl⟩ := (foot P).symm.surjective d
  simp only [visit,Equiv.apply_symm_apply] at hv
  subst l
  exact ⟨j,rfl⟩

end Traces
end UniqueShortestPaths.Surface
end

/-! Compare intervals derived from the attaching map with positive
arcs of a witness. Near a corner a positive arm enters on the left
of its recovered interval and a negative arm on the right. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar
open scoped Classical unitInterval Real
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F : J → C(Disk,X)} {i : J}

theorem angle_lift {arm : C(I,Disk)} {b : Bool} (hp : PositiveArc arm b)
    (z : Disk) (hz : ‖z.val‖ = 1) (h : ‖(arm 0).val‖ = 1) :
    ∃ f : I → ℝ, Continuous f ∧ (∀ t, pointAt z hz (f t) = arm t) ∧
      (if b then (-π < f 0 ∧ f 0 ≤ π ∧ StrictAnti f)
       else (-π ≤ f 0 ∧ f 0 < π ∧ StrictMono f)) := by
  obtain ⟨p,hp,hs,he⟩ := hp
  let q (t : I) := if b then p (unitInterval.symm t) else p t
  have hq : Continuous q := by cases b <;> simp [q] <;> fun_prop
  have eq (t : I) : (arm t).val = (Circle.exp (q t)).val := by
    cases b
    · exact he t
    simpa [q] using he (unitInterval.symm t)
  let x := cutAngle z ((),arm 0)
  have xl : -π < x := Complex.neg_pi_lt_arg _
  have xu : x ≤ π := Complex.arg_le_pi _
  have hcut : pointAt z hz x = arm 0 := pointAt_cut hz ((),arm 0) h
  let y := if b = false ∧ x = π then -π else x
  have hy : pointAt z hz y = arm 0 := by
    unfold y
    split
    next hx => rw [wrap,← hx.2,hcut]
    exact hcut
  let f (t : I) := y + (q t - q 0)
  have h0 : f 0 = y := by simp [f]
  refine ⟨f,by unfold f;fun_prop,?_,?_⟩
  · intro t
    have hval : -(Circle.exp y).val * z.val = (Circle.exp (q 0)).val :=
      (congrArg Subtype.val hy).trans (eq 0)
    apply Subtype.ext
    rw [eq]
    change -(Circle.exp (y + (q t - q 0))).val * z.val = _
    rw [Circle.exp_add,Circle.coe_mul]
    calc
      _ = (-(Circle.exp y).val * z.val) * (Circle.exp (q t - q 0)).val := by ring
      _ = _ := by rw [hval,← Circle.coe_mul,← Circle.exp_add,add_sub_cancel]
  rw [h0]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    have hyy : -π ≤ y ∧ y < π := by
      unfold y
      split
      · exact ⟨le_rfl,by linarith [Real.pi_pos]⟩
      next h => exact ⟨xl.le,xu.lt_of_ne (fun k => h ⟨rfl,k⟩)⟩
    refine ⟨hyy.1,hyy.2,?_⟩
    intro a c hac
    have hq' : q a < q c := hs hac
    unfold f
    linarith
  simp only [ite_true]
  have ey : y = x := by simp [y]
  refine ⟨ey.symm ▸ xl,ey.symm ▸ xu,?_⟩
  intro a c hac
  have hq' : q c < q a := hs (by
    change 1-c.val < 1-a.val
    exact sub_lt_sub_left (show a.val < c.val from hac) _)
  unfold f
  linarith

theorem near_angle {a b : ℝ} {f : I → ℝ} (hc : Continuous f)
    (h : ∀ t, 0 < t → f t ∈ Ioo (-π) π → f t ∈ Ioo a b)
    (h0 : f 0 ∉ Ioo a b) (rev : Bool)
    (ho : if rev then (-π < f 0 ∧ f 0 ≤ π ∧ StrictAnti f)
       else (-π ≤ f 0 ∧ f 0 < π ∧ StrictMono f)) :
    f 0 = if rev then b else a := by
  have hz : (0 : I) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  cases rev
  · simp only [Bool.false_eq_true,ite_false] at ho ⊢
    have aux (u : ℝ) (hu : f 0 < u) : a < u ∧ f 0 < b := by
      obtain ⟨t,ht,ht',_⟩ := mem_closure_iff.mp hz _ (isOpen_Iio.preimage hc) (lt_min hu ho.2.1)
      have hle := ho.2.2 ht'
      obtain ⟨ha,hb⟩ := h t ht' ⟨ho.1.trans_lt hle,(lt_min_iff.mp ht).2⟩
      exact ⟨ha.trans (lt_min_iff.mp ht).1,hle.trans hb⟩
    exact le_antisymm (le_of_not_gt fun he => h0 ⟨he,(aux _ ho.2.1).2⟩)
      (le_of_not_gt fun he => (aux a he).1.false)
  simp only [ite_true] at ho ⊢
  have aux (u : ℝ) (hu : u < f 0) : u < b ∧ a < f 0 := by
    obtain ⟨t,ht,ht',_⟩ := mem_closure_iff.mp hz _ (isOpen_Ioi.preimage hc) (max_lt hu ho.1)
    have hle := ho.2.2 ht'
    obtain ⟨ha,hb⟩ := h t ht' ⟨(max_lt_iff.mp ht).2,hle.trans_le ho.2.1⟩
    exact ⟨(max_lt_iff.mp ht).1.trans hb,ha.trans hle⟩
  exact le_antisymm (le_of_not_gt fun he => (aux b he).1.false)
    (le_of_not_gt fun he => h0 ⟨(aux _ ho.1).2,he⟩)

end UniqueShortestPaths.Surface
end

/-! Any positive traversal with adjacent source arms gives exactly
the same cyclic word as the one extracted from the whole face map. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Round
open Set Topology Pairing Polar
open scoped Classical unitInterval Real
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F : J → C(Disk,X)} {i : J}

variable (r : Round s F i)

def endpoint (d : OnFace s F i) (b : Bool) :=
  pointAt r.z r.hz (if b then r.pieces.b d else r.pieces.a d)

theorem at_endpoint (d : OnFace s F i) (b : Bool) :
    F i (r.endpoint d b) = s.vertex (s.pole d.val (xor b (r.sign d))) := by
  obtain ⟨_,hl,hr,hm,_⟩ := r.traverse d
  cases b
  · simp only [endpoint,Bool.false_eq_true,ite_false]
    rw [hm _ (left_mem_Icc.mpr (r.pieces.lt d).le),hl,s.bound]
    simp
  simp only [endpoint,ite_true]
  rw [hm _ (right_mem_Icc.mpr (r.pieces.lt d).le),hr,s.bound]
  simp

theorem identifies (d : OnFace s F i) {a : C(I,Disk)} {rev : Bool} (ha : PositiveArc a rev)
    (hz : ‖(a 0).val‖ = 1) (hc : F i (a 0) ∈ range s.vertex)
    (hi : ∀ t, 0 < t → F i (a t) ∈ s.edge d.val '' innerSeg) :
    a 0 = r.endpoint d rev := by
  obtain ⟨f,hf,he,ho⟩ := angle_lift ha r.z r.hz hz
  have hr := (r.traverse d).2.2.2.2
  have step (t : I) (ht : 0 < t) (hw : f t ∈ Ioo (-π) π) :
      f t ∈ Ioo (r.pieces.a d) (r.pieces.b d) := by
    have h : (i,pointAt r.z r.hz (f t)) ∈ fillAll F ⁻¹' (s.edge d.val '' innerSeg) := by
      rw [he]
      exact hi t ht
    rw [← hr] at h
    obtain ⟨u,hu,hu'⟩ := h
    have eq := window r.z r.hz
      (show u ∈ Ioc (-π) π from ⟨(r.pieces.lower d).trans_lt hu.1,
        hu.2.le.trans (r.pieces.upper d)⟩) (show f t ∈ Ioc (-π) π from ⟨hw.1,hw.2.le⟩)
      (Prod.mk.inj hu').2
    exact eq ▸ hu
  have h0 : f 0 ∉ Ioo (r.pieces.a d) (r.pieces.b d) := by
    intro ht
    have h : (i,pointAt r.z r.hz (f 0)) ∈ fillAll F ⁻¹' (s.edge d.val '' innerSeg) := by
      rw [← hr]
      exact ⟨_,ht,rfl⟩
    rw [he] at h
    obtain ⟨v,hv⟩ := hc
    obtain ⟨x,hx,eq⟩ := h
    exact s.away _ _ hx v (eq.trans hv.symm)
  rw [← he,near_angle hf step h0 rev ho]
  rfl

theorem adjacent {d e : OnFace s F i} (h : r.endpoint d true = r.endpoint e false) :
    r.step d = e := by
  let _ := r.nz
  obtain ⟨j,rfl⟩ := r.k.surjective d
  obtain ⟨l,rfl⟩ := r.k.surjective e
  have lt (x y : Fin r.n) (h : x < y) :
      r.pieces.b (r.k x) ≤ r.pieces.a (r.k y) :=
    r.pieces.disjoint (r.ordered h).le (r.k.injective.ne h.ne)
  have hj := r.pieces.lt (r.k j)
  have hl := r.pieces.lt (r.k l)
  have lm : r.pieces.b (r.k j) ∈ Ioc (-π) π :=
    ⟨(r.pieces.lower _).trans_lt hj,r.pieces.upper _⟩
  have rm : r.pieces.a (r.k l) ∈ Ico (-π) π :=
    ⟨r.pieces.lower _,hl.trans_le (r.pieces.upper _)⟩
  change pointAt r.z r.hz (r.pieces.b (r.k j)) = pointAt r.z r.hz (r.pieces.a (r.k l)) at h
  simp only [step,r.k.symm_apply_apply]
  apply congrArg r.k
  rcases rm.1.eq_or_lt with he|he
  · rw [← he,wrap] at h
    have hb := window r.z r.hz lm ⟨by linarith [Real.pi_pos],le_rfl⟩ h
    have hn : ¬ j.val + 1 < r.n := by
      intro h'
      let t : Fin r.n := ⟨_,h'⟩
      have ht := (lt j t (by exact Nat.lt_succ_self _)).trans_lt (r.pieces.lt _)
      exact (ht.trans_le (r.pieces.upper _)).ne hb
    have hz : l = 0 := by
      by_contra hne
      have hh := (r.pieces.lt (r.k 0)).trans_le (lt 0 l (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)))
      exact ((r.pieces.lower _).trans_lt hh).ne he
    rw [advance,dite_eq_right hn,hz]
  have hb := window r.z r.hz lm ⟨he,rm.2.le⟩ h
  have hlt : j < l := r.ordered.monotone.reflect_lt (show r.pieces.a (r.k j) < r.pieces.a (r.k l)
    from hj.trans_eq hb)
  have hn : j.val+1 < r.n := lt_of_le_of_lt hlt l.isLt
  let t : Fin r.n := ⟨j.val+1,hn⟩
  have eq : t = l := by
    refine le_antisymm (show t ≤ l from hlt) (le_of_not_gt fun htl => ?_)
    have hl' := (lt j t (by exact Nat.lt_succ_self _)).trans_lt (r.pieces.lt _)
    exact (hl'.trans_le (lt t l htl)).ne hb
  rw [advance,dite_eq_left hn]
  exact eq

end UniqueShortestPaths.Surface.Round
end

/-! Reading any supplied positive trace partition through the intrinsic
circle traversal recovers all its original path labels. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar
open scoped Classical unitInterval Real
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F : J → C(Disk,X)} {i : J} {P Q : J → Path V}

def rotate (P : J → Path V) (x : Corner P) : Corner P :=
  ⟨x.1,advance x.2⟩

theorem tip_rotate (P : J → Path V) (d : Dart P) : tip P d = rotate P (foot P d) := by
  cases d with
  | inl i => rw [tip_close,foot_close];simp [rotate]
  | inr d => rw [tip_ordinary,foot_ordinary];simp [rotate,advance_ord]

theorem at_foot (P : J → Path V) (d : Dart P) :
    endAt P d false = color P (foot P d) := by
  cases d with
  | inl i => rw [foot_close];simp [endAt,ends,color]
  | inr d =>
    rw [foot_ordinary]
    simp only [endAt,ends,label,← Path.endpoints,color,Bool.false_eq_true,ite_false]

namespace Traces
variable (a : Traces s P F) (u : J → Bool) (ha : a.InOrder u)

include ha in
theorem recover [Finite J] [T2Space X] (hf : Attached s F) (i : J)
    (r : Round s F i) : Nonempty (r.Word (u i) (a.name (.inl i)) (P i)) := by
  obtain ⟨k,hk⟩ := a.slots hf i
  let D (j : Fin ((P i).sides.length+1)) : Dart P := (foot P).symm ⟨i,j⟩
  have hd (j) : foot P (D j) = ⟨i,j⟩ := (foot P).apply_symm_apply _
  have hv (j) : visit P (D j) = i := by rw [visit,hd]
  have he (j) (b : Bool) :
      a.arm (D j) b 0 = r.endpoint (k j) (xor (u i) b) := by
    refine r.identifies (k j) ?_ (a.circle _ _ _) ?_ ?_
    · simpa only [hv] using ha.2 (D j) b
    · exact ⟨endAt P (D j) b,by rw [← a.corner,hv]⟩
    intro t ht
    rw [hk]
    simpa only [hv,D] using a.interior (D j) b t ht
  refine ⟨⟨k,?_,?_,?_⟩⟩
  · rw [hk,← foot_close,(foot P).symm_apply_apply]
  · intro j
    have eh : tip P (D j) = foot P (D (advance j)) := by rw [tip_rotate,hd,hd];rfl
    have eq := ha.1 _ _ eh
    rw [he,he] at eq
    unfold Round.Forward
    cases h : u i
    · rw [h] at eq
      exact r.adjacent eq
    rw [h] at eq
    exact r.adjacent eq.symm
  intro j
  have eq := a.corner (D j) false
  rw [hv,he,at_foot,hd,r.at_endpoint] at eq
  apply s.injective
  simpa [color,Round.start,Round.direction] using eq.symm

include ha in
theorem recovers [Finite J] [T2Space X] (hf : Attached s F) (r : ∀ j, Round s F j)
    (c : J → E) (hc : ∀ j, a.name (.inl j) = c j) :
    Nonempty (Words s F c u P) := by
  have hw (i : J) : Nonempty ((r i).Word (u i) (c i) (P i)) := by
    rw [← hc]
    exact a.recover u ha hf i _
  exact ⟨⟨r,fun i => Classical.choice (hw i)⟩⟩

end Traces

namespace Cellulation
variable (q : Cellulation P Q E X)
theorem recover (h : q.Oriented) : (q.asDecomposition h.1).Directed P Q := by
  let d := q.asDecomposition h.1
  let _ := d.hausdorff
  let _ := d.finite.1
  obtain ⟨r,t,_⟩ := d.extract
  exact ⟨h.2.1.1,q.left.recovers _ h.2.2.1 d.left r d.close (fun _ => rfl),
    q.right.recovers _ h.2.2.2 d.right t d.close (fun i => (q.closing i).symm)⟩
end Cellulation
end UniqueShortestPaths.Surface
end
