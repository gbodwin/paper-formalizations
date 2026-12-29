import LengthExpander.GenericUnion

/-! Approved layer construction and stagewise dispersion estimates. -/
namespace LengthExpander.AppendixProposal
open SimpleGraph Finset Generic
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [Fintype V] [Fintype W] {k : ℕ}

noncomputable def freq (E : Fin k → SimpleGraph W) (e : Sym2 W) :=
  (univ.filter (fun i => e ∈ (E i).edgeFinset)).card

theorem freq_pos (E : Fin k → SimpleGraph W) (e : Sym2 W) :
    0 < freq E e ↔ ∃ i, e ∈ (E i).edgeFinset := by
  simp [freq,Finset.card_pos,Finset.Nonempty]

def layer (E : Fin k → SimpleGraph W) (j : ℕ) : SimpleGraph W where
  Adj x y := j < freq E s(x,y)
  symm.symm x y h := by rwa [Sym2.eq_swap]
  loopless.irrefl x h := by
    obtain ⟨i,hi⟩ := (freq_pos E s(x,x)).mp (Nat.zero_lt_of_lt h)
    simp at hi

theorem layer_zero (E : Fin k → SimpleGraph W) (x y : W) :
    (layer E 0).Adj x y ↔ ∃ i, (E i).Adj x y := by
  change 0 < freq E s(x,y) ↔ _; simpa using freq_pos E s(x,y)

theorem layer_mem (E : Fin k → SimpleGraph W) (e : Sym2 W) (j : ℕ) :
    e ∈ (layer E j).edgeFinset ↔ j < freq E e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact mem_edgeFinset

theorem count_layers (E : Fin k → SimpleGraph W) :
    ∑ i, (E i).edgeFinset.card = ∑ j : Fin (k+1), (layer E j.val).edgeFinset.card := by
  classical
  have card (H : SimpleGraph W) : H.edgeFinset.card =
      ∑ e : Sym2 W, if e ∈ H.edgeFinset then 1 else 0 := by
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    congr 1; ext; simp
  simp_rw [card, layer_mem]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin (k+1))))]
  refine sum_congr rfl ?_
  intro e _
  have hf : freq E e ≤ k := by
    unfold freq
    exact (card_filter_le _ _).trans (by simp)
  let t : Fin (k+1) := ⟨freq E e,by omega⟩
  have he : (univ.filter (fun j : Fin (k+1) => j.val < freq E e)) = Iio t := by
    ext j; simp [t,Fin.lt_def]
  rw [← sum_filter,← sum_filter,he]
  simp [t,freq]

def possible (π : W → V) (H : SimpleGraph W) (u v : V) : Prop :=
  ∃ x y, π x = u ∧ π y = v ∧ Close H x y

noncomputable def best (A : NodeWeight V) (π : W → V) (H : SimpleGraph W) : Demand V :=
  (exists_maximal_supported_demand A (possible π H)).choose

omit [Fintype W] in
theorem best_spec (A : NodeWeight V) (π : W → V) (H : SimpleGraph W) :
    Respects (best A π H) A ∧ (∀ u v, 0 < best A π H u v → possible π H u v) ∧
    ∀ D : Demand V, Respects D A → (∀ u v, 0 < D u v → possible π H u v) →
      demandSize D ≤ demandSize (best A π H) :=
  (exists_maximal_supported_demand A (possible π H)).choose_spec

theorem best_mass {A : NodeWeight V} {π : W → V} {d : ℕ}
    (hd : 0 < d) (hf : ∀ u, (vertexFiber π u).card ≤ d*A u) (H : SimpleGraph W) :
    Fintype.card H.support ≤ 2*d*demandSize (best A π H) := by
  obtain ⟨B,hB,hrel,hcard⟩ := support_demand H
  have hb := pushDemand_respects π hB
  have hp : Respects (pushDemand π B) (fun u => d*A u) := by
    constructor
    · intro u; exact (hb.1 u).trans (by simpa using hf u)
    · intro u; exact (hb.2 u).trans (by simpa using hf u)
  obtain ⟨C,hC,hsub,hm⟩ := exists_integral_of_scaled_budgets _ A d hd hp
  rw [pushDemand_size,hcard] at hm
  refine hm.trans (Nat.mul_le_mul_left _ ((best_spec A π H).2.2 C hC ?_))
  intro u v huv
  obtain ⟨x,y,hx,hy,hxy⟩ := pushDemand_positive π (hsub u v huv)
  exact ⟨x,y,hx,hy,hrel x y hxy⟩

noncomputable def disperse (A : NodeWeight V) (π : W → V)
    (E : Fin k → SimpleGraph W) : Demand V :=
  fun u v => ∑ j : Fin (k+1), best A π (layer E j.val) u v

theorem repaired_A6 {A : NodeWeight V} {π : W → V} {d K : ℕ}
    (D : Fin k → Demand V) (E : Fin k → SimpleGraph W)
    (hd : 0 < d) (hf : ∀ u, (vertexFiber π u).card ≤ d*A u)
    (hm : ∀ i, d*demandSize (D i) ≤ 2*(E i).edgeFinset.card)
    (hc : ForestBound (layer E 0) K) :
    ∑ i, demandSize (D i) ≤ 4*K*demandSize (disperse A π E) := by
  classical
  have hsize : demandSize (disperse A π E) =
      ∑ j : Fin (k+1), demandSize (best A π (layer E j.val)) := by
    unfold demandSize disperse
    simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin (k+1))))]
  have hl (j : Fin (k+1)) : (layer E j.val).edgeFinset.card ≤
      K*(2*d*demandSize (best A π (layer E j.val))) := by
    have hcov : ForestBound (layer E j.val) K := by
      obtain ⟨P,ha,hcov⟩ := hc
      exact ⟨P,ha,fun x y h => hcov x y (Nat.zero_lt_of_lt h)⟩
    exact (forest_support hcov).trans (Nat.mul_le_mul_left _ (best_mass hd hf _))
  have h := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [← mul_sum,← mul_sum,count_layers] at h
  have hh := sum_le_sum (s := univ) (fun j _ => hl j)
  rw [← mul_sum,← mul_sum,← hsize] at hh
  apply Nat.le_of_mul_le_mul_left _ hd
  exact (h.trans (Nat.mul_le_mul_left 2 hh)).trans_eq (by ring)

theorem directed_A6 {A : NodeWeight V} {D : Fin k → Demand V} {K : ℕ}
    (a : ∀ i, DemandAllocation (D i) A)
    (hc : ForestBound (familyGraph a) K) :
    ∑ i, demandSize (D i) ≤
      4*K*demandSize (disperse A copyVertex (fun i => (a i).graph)) := by
  let E := fun i => (a i).graph
  have he : layer E 0 = familyGraph a := by ext x y; exact layer_zero E x y
  refine repaired_A6 D E (d := 2) (by decide)
    (fun u => (copy_vertexFiber_card u).le) ?_ (he.symm ▸ hc)
  intro i
  rw [← (a i).graph_edge_card]
  exact le_of_eq (by simp [E,SimpleGraph.edgeFinset,Set.toFinset_card])

/-- A.1 on its literal domain. The same copy edge can contribute to two
ordered demand entries, and counts once on the diagonal. -/
noncomputable def literal (π : W → V) (H : SimpleGraph W) : Demand V :=
  fun u v => ∑ e ∈ H.edgeFinset, if e.map π = s(u,v) then 1 else 0

theorem literal_mass (π : W → V) (H : SimpleGraph W) :
    demandSize (literal π H) ≤ 2*H.edgeFinset.card := by
  classical
  have pairBound (p : Sym2 V) :
      (∑ u : V, ∑ v : V, if p = s(u,v) then (1:ℕ) else 0) ≤ 2 := by
    induction p using Sym2.inductionOn with
    | _ x y =>
      calc
        _ ≤ ∑ u : V, ∑ v : V, ((if u=x ∧ v=y then 1 else 0) +
              (if u=y ∧ v=x then 1 else 0)) := by
          refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
          simp only [Sym2.eq_iff]
          split_ifs <;> grind
        _ = 2 := by simp [sum_add_distrib,ite_and]
  unfold demandSize literal
  simp_rw [sum_comm (s := (univ : Finset V)) (t := H.edgeFinset)]
  exact (sum_le_sum (fun e _ => pairBound (e.map π))).trans_eq (by simp [mul_comm])

theorem literal_A6 {A : NodeWeight V} {π : W → V} {K : ℕ}
    (E : Fin k → SimpleGraph W) (hf : ∀ u, (vertexFiber π u).card = A u)
    (hc : ForestBound (layer E 0) K) :
    ∑ i, demandSize (literal π (E i)) ≤ 4*K*demandSize (disperse A π E) := by
  exact repaired_A6 _ E (d := 1) one_pos (by simp [hf])
    (fun i => by simpa using literal_mass π (E i)) hc

variable {G : SimpleGraph V} {w : ℕ → EdgeLength V} {h s : ℝ}
    {D : Fin k → Demand V} {A : NodeWeight V} {π : W → V}
    {E : Fin k → SimpleGraph W}

structure StageMatch (E : Fin k → SimpleGraph W) (π : W → V) (D : Fin k → Demand V) : Prop where
  matching : ∀ i x y z, (E i).Adj x z → (E i).Adj y z → x = y
  trace : ∀ i x y, (E i).Adj x y → 0 < D i (π x) (π y) ∨ 0 < D i (π y) (π x)

omit [Fintype V] in
theorem literal_trace (E : Fin k → SimpleGraph W) (π : W → V)
    (hm : ∀ i x y z, (E i).Adj x z → (E i).Adj y z → x = y) :
    StageMatch E π (fun i => literal π (E i)) := by
  refine ⟨hm,?_⟩
  intro i x y hxy
  left
  apply (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mpr
  exact ⟨s(x,y),mem_edgeFinset.mpr hxy,by simp⟩

theorem directed_trace (a : ∀ i, DemandAllocation (D i) A) :
    StageMatch (fun i => (a i).graph) copyVertex D := by
  refine ⟨fun i => (a i).graph_matching,?_⟩
  intro i x y hxy
  exact (a i).graph_property (fun u v => 0 < D i u v ∨ 0 < D i v u)
    (fun _ _ h => h.symm) (fun _ _ h => Or.inl h) hxy

omit [Fintype W] in
theorem edge_geometry (m : StageMatch E π D) (geo : RealSequentialDemandGeometry G w h s D)
    (i : Fin k) {x y} (he : (E i).Adj x y) :
    Near G (w i.val) h (π x) (π y) ∧ Far G (w (i.val+1)) (h*s) (π x) (π y) := by
  rcases m.trace i x y he with hp | hp
  · exact ⟨geo.near i _ _ hp,geo.far i _ _ hp⟩
  · exact ⟨near_symm (geo.near i _ _ hp),far_symm (geo.far i _ _ hp)⟩

theorem once (m : StageMatch E π D) (geo : RealSequentialDemandGeometry G w h s D)
    (hh : 0 ≤ h) (hs : 2 ≤ s) (x y : W) : freq E s(x,y) ≤ 1 := by
  have excl (i j : Fin k) (hij : i < j) (hi : (E i).Adj x y) (hj : (E j).Adj x y) : False := by
    obtain ⟨p,hp⟩ := near_length_mono (geo.monotone (i.val+1) j.val hij)
      (edge_geometry m geo j hj).1
    have hf := (edge_geometry m geo i hi).2 p
    nlinarith
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := mem_edgeFinset.mp (mem_filter.mp hi).2
  have hj' := mem_edgeFinset.mp (mem_filter.mp hj).2
  exact le_antisymm (le_of_not_gt (fun h => excl j i h hj' hi'))
    (le_of_not_gt (fun h => excl i j h hi' hj'))

theorem no_repetitions (m : StageMatch E π D)
    (geo : RealSequentialDemandGeometry G w h s D) (hh : 0 ≤ h) (hs : 2 ≤ s) (A : NodeWeight V) :
    disperse A π E = best A π (layer E 0) := by
  funext u v
  unfold disperse
  rw [sum_eq_single (0 : Fin (k+1))]
  · rfl
  · intro j _ hj
    have hn : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    by_contra hz
    obtain ⟨x,y,_,_,hxy⟩ := (best_spec A π (layer E j.val)).2.1 u v (Nat.pos_of_ne_zero hz)
    rcases hxy with he | ⟨z,he,_⟩
    · exact (not_lt_of_ge ((once m geo hh hs x y).trans hn)) he
    · exact (not_lt_of_ge ((once m geo hh hs x z).trans hn)) he
  · simp

theorem close_geometry (m : StageMatch E π D) (geo : RealSequentialDemandGeometry G w h s D)
    (hh : 0 ≤ h) {u v} (huv : possible π (layer E 0) u v) :
    Near G (w 0) (2*h) u v ∧ Far G (w k) (h*(s-1)) u v := by
  have early {x y : W} {i : Fin k} (he : (E i).Adj x y) : Near G (w 0) h (π x) (π y) :=
    near_length_mono (geo.monotone 0 i.val (Nat.zero_le _)) (edge_geometry m geo i he).1
  have late {x z y : W} {i j : Fin k} (hi : (E i).Adj x z) (hj : (E j).Adj z y)
      (hij : i < j) : Far G (w k) (h*(s-1)) (π x) (π y) := by
    have hn := near_length_mono (geo.monotone (i.val+1) j.val hij) (edge_geometry m geo j hj).1
    exact far_length_mono (geo.monotone (i.val+1) k i.isLt)
      (dispersed_pair_far (edge_geometry m geo i hi).2 hn)
  obtain ⟨x,y,rfl,rfl,hxy⟩ := huv
  rcases hxy with he | ⟨z,hxz,hzy,hne⟩
  · obtain ⟨i,hi⟩ := (layer_zero E x y).mp he
    obtain ⟨p,hp⟩ := early hi
    refine ⟨⟨p,by linarith⟩,?_⟩
    intro q
    have hf := far_length_mono (geo.monotone (i.val+1) k i.isLt)
      (edge_geometry m geo i hi).2 q
    linarith
  · obtain ⟨i,hi⟩ := (layer_zero E x z).mp hxz
    obtain ⟨j,hj⟩ := (layer_zero E z y).mp hzy
    refine ⟨by simpa only [two_mul] using near_triangle (early hi) (early hj),?_⟩
    rcases lt_trichotomy i j with hij | hij | hji
    · exact late hi hj hij
    · subst j; exact False.elim (hne (m.matching i x y z hi hj.symm))
    · exact far_symm (late hj.symm hi.symm hji)

theorem dispersion_geometry {Cs : List (EdgeLength V)} {w₀ : EdgeLength V}
    {D : Fin Cs.length → Demand V} {E : Fin Cs.length → SimpleGraph W}
    (A : NodeWeight V) (m : StageMatch E π D)
    (geo : RealSequentialDemandGeometry G (sequenceWeight w₀ (h*s) Cs) h s D)
    (hh : 0 ≤ h) (hs : 2 ≤ s) :
    CutWitness G w₀ (realUnionCut Cs s) A (2*h) ((s-1)/2) (disperse A π E) := by
  rw [no_repetitions m geo hh hs]
  obtain ⟨hb,hsupp,_⟩ := best_spec A π (layer E 0)
  refine ⟨hb,?_,?_⟩
  · intro u v hp
    simpa only [sequenceWeight_zero] using (close_geometry m geo hh (hsupp u v hp)).1
  · intro u v hp
    have hfar := (close_geometry m geo hh (hsupp u v hp)).2
    rw [sequenceWeight_eq_prefix,List.take_length] at hfar
    rw [show (2*h)*((s-1)/2) = h*(s-1) by ring]
    unfold realUnionCut
    rw [rescaled_cut_identity w₀ (totalCut Cs) (by linarith : 1 < s)]
    exact hfar

/-- The arbitrary witness conclusion uses actual input mass. -/
theorem repaired_A7 {Cs : List (EdgeLength V)} {w₀ : EdgeLength V}
    {D : Fin Cs.length → Demand V} {E : Fin Cs.length → SimpleGraph W}
    {d K : ℕ} (hd : 0 < d) (hf : ∀ u, (vertexFiber π u).card ≤ d*A u)
    (hm : ∀ i, d*demandSize (D i) ≤ 2*(E i).edgeFinset.card)
    (hc : ForestBound (layer E 0) K) (m : StageMatch E π D)
    (geo : RealSequentialDemandGeometry G (sequenceWeight w₀ (h*s) Cs) h s D)
    (hh : 0 ≤ h) (hs : 2 ≤ s) :
    CutWitness G w₀ (realUnionCut Cs s) A (2*h) ((s-1)/2) (disperse A π E) ∧
    ∑ i, demandSize (D i) ≤ 4*K*demandSize (disperse A π E) := by
  exact ⟨dispersion_geometry A m geo hh hs,repaired_A6 D E hd hf hm hc⟩

/-- The printed maximum-volume bound follows whenever all stage witnesses attain. -/
theorem attaining_A7 {Cs : List (EdgeLength V)} {w₀ : EdgeLength V}
    {D : Fin Cs.length → Demand V} {E : Fin Cs.length → SimpleGraph W}
    {d K : ℕ} (hd : 0 < d) (hf : ∀ u, (vertexFiber π u).card ≤ d*A u)
    (hm : ∀ i, d*demandSize (D i) ≤ 2*(E i).edgeFinset.card)
    (hc : ForestBound (layer E 0) K) (m : StageMatch E π D)
    (geo : RealSequentialDemandGeometry G (sequenceWeight w₀ (h*s) Cs) h s D)
    (att : ∀ i, demandSize (D i) =
      demandVolume G (sequenceWeight w₀ (h*s) Cs i.val) Cs[i.val] A h s)
    (hh : 0 ≤ h) (hs : 2 ≤ s) :
    CutWitness G w₀ (realUnionCut Cs s) A (2*h) ((s-1)/2) (disperse A π E) ∧
    sequenceVolume G A h s w₀ Cs ≤ 4*K*demandSize (disperse A π E) := by
  obtain ⟨hw,hb⟩ := repaired_A7 hd hf hm hc m geo hh hs
  refine ⟨hw,?_⟩
  rw [sequenceVolume_eq_sum]
  exact (sum_congr rfl fun i _ => (att i).symm).trans_le hb

/-- In particular the A.1 data themselves suffice where the printed representation exists. -/
theorem literal_A7 {Cs : List (EdgeLength V)} {w₀ : EdgeLength V}
    {E : Fin Cs.length → SimpleGraph W} {K : ℕ}
    (hf : ∀ u, (vertexFiber π u).card = A u)
    (hm : ∀ i x y z, (E i).Adj x z → (E i).Adj y z → x = y)
    (hc : ForestBound (layer E 0) K)
    (geo : RealSequentialDemandGeometry G (sequenceWeight w₀ (h*s) Cs) h s
       (fun i => literal π (E i)))
    (att : ∀ i, demandSize (literal π (E i)) =
      demandVolume G (sequenceWeight w₀ (h*s) Cs i.val) Cs[i.val] A h s)
    (hh : 0 ≤ h) (hs : 2 ≤ s) :
    CutWitness G w₀ (realUnionCut Cs s) A (2*h) ((s-1)/2) (disperse A π E) ∧
    sequenceVolume G A h s w₀ Cs ≤ 4*K*demandSize (disperse A π E) :=
  attaining_A7 (d := 1) one_pos (by simp [hf]) (fun i => by simpa using literal_mass π (E i))
    hc (literal_trace E π hm) geo att hh hs

theorem directed_count (a : ∀ i, DemandAllocation (D i) A) (i : Fin k) :
    2*demandSize (D i) ≤ 2*(a i).graph.edgeFinset.card := by
  rw [← (a i).graph_edge_card]
  exact le_of_eq (by simp [SimpleGraph.edgeFinset,Set.toFinset_card])

/-- For fully ordered demands the very same dispersion can use the cap on
N vertices, even though directed allocations use two disjoint role pools. -/
theorem role_transfer (a : ∀ i, DemandAllocation (D i) A)
    (geo : RealSequentialDemandGeometry G w h s D)
    {K : ℕ} (cap : ArboricityCap A s K) (hh : 0 ≤ h) (hs : 2 ≤ s) :
    ∑ i, demandSize (D i) ≤
      4*K*demandSize (disperse A copyVertex (fun i => (a i).graph)) := by
  classical
  let E := fun i => (a i).graph
  have he : layer E 0 = familyGraph a := by ext x y; exact layer_zero E x y
  rw [no_repetitions (directed_trace a) geo hh hs,he,mul_assoc]
  have hfloor := (floor_threshold_bounds hs).1
  have gi := geo.toFloor hh (by linarith : 0 ≤ s)
  have hp := gi.parallelGreedy a hh (by omega)
  refine roles_card a (gi.supportDisjoint hh (by omega)) ?_ _ ?_
  · intro i t ht
    have hu := ((a i).source_vertex t).symm.trans
      ((congrArg Sigma.fst ht).trans ((a i).target_vertex t))
    have hf := geo.far i t.1 t.2.1 (Nat.zero_lt_of_lt t.2.2.isLt)
    rw [← hu] at hf
    have hz := hf .nil
    rw [walkLength_nil] at hz
    exact (not_lt_of_ge (mul_nonneg hh (by linarith : 0 ≤ s))) hz
  intro f
  let H := (familyGraph a).comap (role f)
  have hp' := parallelGreedy_comap hp (role f) (role_inj f)
  have hcov := cap H _ ((real_parallelGreedy_iff_floor (by linarith : 0 ≤ s)).mpr hp')
  apply (forest_support hcov).trans
  apply Nat.mul_le_mul_left
  obtain ⟨B,hB,hrel,hcard⟩ := support_demand H
  let π := fun x : DemandCopies A => x.1
  rw [← hcard,← pushDemand_size π B]
  apply (best_spec A copyVertex (familyGraph a)).2.2
  · have hb := pushDemand_respects π hB
    have he' : (fun u => (vertexFiber π u).card * 1) = A := by
      funext u
      let eqv : {x : DemandCopies A // x.1 = u} ≃ Fin (A u) := {
        toFun := fun x => x.property ▸ x.val.2
        invFun := fun i => ⟨⟨u,i⟩,rfl⟩
        left_inv := by rintro ⟨⟨v,i⟩,h⟩; change v = u at h; subst v; rfl
        right_inv := by intro i; rfl }
      simpa [π,vertexFiber,Fintype.card_subtype] using Fintype.card_congr eqv
    rwa [he'] at hb
  · intro u v huv
    obtain ⟨x,y,hx,hy,hxy⟩ := pushDemand_positive π huv
    refine ⟨role f x,role f y,(role_vertex f x).trans hx,(role_vertex f y).trans hy,?_⟩
    rcases hrel x y hxy with he' | ⟨z,hxz,hzy,hne⟩
    · exact Or.inl he'
    · exact Or.inr ⟨role f z,hxz,hzy,fun hd => hne (role_inj f hd)⟩

/-- Ordered version. The same output obeys both the actual directed-graph
estimate and the original N-vertex estimate, without substituting 2N into
the hypothesis of Lemma 4.2. -/
theorem directed_A7 {Cs : List (EdgeLength V)} {w₀ : EdgeLength V}
    {D : Fin Cs.length → Demand V} (a : ∀ i, DemandAllocation (D i) A)
    (geo : RealSequentialDemandGeometry G (sequenceWeight w₀ (h*s) Cs) h s D)
    (att : ∀ i, demandSize (D i) =
      demandVolume G (sequenceWeight w₀ (h*s) Cs i.val) Cs[i.val] A h s)
    (hh : 0 ≤ h) (hs : 2 ≤ s) :
    let Q := disperse A copyVertex (fun i => (a i).graph)
    CutWitness G w₀ (realUnionCut Cs s) A (2*h) ((s-1)/2) Q ∧
    (∀ K, ForestBound (familyGraph a) K → sequenceVolume G A h s w₀ Cs ≤ 4*K*demandSize Q) ∧
    (∀ K, ArboricityCap A s K → sequenceVolume G A h s w₀ Cs ≤ 4*K*demandSize Q) := by
  have hv : sequenceVolume G A h s w₀ Cs = ∑ i, demandSize (D i) := by
    rw [sequenceVolume_eq_sum]
    exact sum_congr rfl fun i _ => (att i).symm
  dsimp only
  rw [hv]
  exact ⟨dispersion_geometry A (directed_trace a) geo hh hs,
    fun _ hc => directed_A6 a hc,fun _ cap => role_transfer a geo cap hh hs⟩

theorem all_cuts (G : SimpleGraph V) (A : NodeWeight V) (w₀ : EdgeLength V)
    (h s : ℝ) (Cs : List (EdgeLength V)) (hc : NonnegativeCuts Cs)
    (hh : 0 ≤ h) (hs : 2 ≤ s) :
    ∃ (D : Fin Cs.length → Demand V) (a : ∀ i, DemandAllocation (D i) A),
      (∀ i, Respects (D i) A) ∧
      RealSequentialDemandGeometry G (sequenceWeight w₀ (h*s) Cs) h s D ∧
      (∀ i, demandSize (D i) =
        demandVolume G (sequenceWeight w₀ (h*s) Cs i.val) Cs[i.val] A h s) ∧
      let Q := disperse A copyVertex (fun i => (a i).graph)
      CutWitness G w₀ (realUnionCut Cs s) A (2*h) ((s-1)/2) Q ∧
      (∀ K, ForestBound (familyGraph a) K → sequenceVolume G A h s w₀ Cs ≤ 4*K*demandSize Q) ∧
      (∀ K, ArboricityCap A s K → sequenceVolume G A h s w₀ Cs ≤ 4*K*demandSize Q) := by
  obtain ⟨D,hr,ha,geo⟩ := real_nonnegativeCut_geometry G A w₀ h s Cs hc hh (by linarith)
  let a := fun i => demandAllocation (hr i)
  exact ⟨D,a,hr,geo,ha,directed_A7 a geo ha hh hs⟩

end LengthExpander.AppendixProposal
