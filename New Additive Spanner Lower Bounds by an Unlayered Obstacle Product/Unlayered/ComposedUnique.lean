import Unlayered.RoundDetours
import Unlayered.PrunedRoutes
namespace Unlayered.ComposedUnique
open SimpleGraph Product Grid Finset
open scoped Classical
noncomputable section

theorem path_eq {V : Type*} {G : SimpleGraph V} {s t : V} (p q : G.Walk s t)
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ e ∈ p.edges, e ∈ q.edges) : p = q := by
  induction p with
  | nil => cases Walk.isPath_iff_nil.mp hq;rfl
  | @cons s u t e p ih =>
    cases q with
    | nil => have := h s(s,u) (by simp);contradiction
    | @cons _ v _ f q =>
      have he : u = v := by simpa using hq.eq_snd_of_mem_edges (h s(s,u) (by simp))
      subst v
      have hn := hp.isTrail.edges_nodup
      rw [Walk.edges_cons,List.nodup_cons] at hn
      have heq := ih q ((Walk.cons_isPath_iff ..).mp hp).1 ((Walk.cons_isPath_iff ..).mp hq).1
        (by
          intro a ha
          have hm := h a (by simp [ha])
          rw [Walk.edges_cons,List.mem_cons] at hm
          exact hm.resolve_left (by intro hh;exact hn.1 (hh ▸ ha)))
      rw [heq]

variable {C : Config} {a : C.Demand} {g : ℕ} (M : C.MoveCosts a g)
  {u v w : C.Node} {A B : C.Record} {k l : ℕ}

def Forced (u v : C.Node) (A : C.Record) (k : ℕ) :=
  M.Good u v A k ∧ (M.D v - M.D u = k*C.fee a → ∀ j, C.Here a u j →
    ∀ i, j ≤ i → i < j+k → ∀ e ∈ C.chain a i, e ∈ A)

theorem combine (h : Forced M u v A k) (h' : Forced M v w B l) :
    Forced M u w (A++B) (k+l) := by
  refine ⟨M.append h.1 h'.1,?_⟩
  intro he j hj i hi hit e hem
  rw [Nat.cast_add,add_mul] at he
  have hx : M.D v - M.D u = k*C.fee a := by linarith only [h.1.progress,h'.1.progress,he]
  have hy : M.D w - M.D v = l*C.fee a := by linarith only [he,hx]
  by_cases ht : i < j+k
  · exact List.mem_append_left _ (h.2 hx j hj i hi ht e hem)
  · exact List.mem_append_right _ (h'.2 hy _ (h.1.aligned hx j hj).1 i (by omega) (by omega) e hem)

theorem step (hv : C.Mark v) (h : C.Quiet a u v A) : ∃ k, Forced M u v A k := by
  rcases h with h|⟨b,i,hi,hs,rfl,L,B,rfl,ha,hb,hl⟩
  · exact ⟨0,M.stationary (C.inner_record h) hv,by intros;omega⟩
  have hh := C.inner_record ha
  refine ⟨1,M.forward (hs.mpr rfl) hi hh hb hl,?_⟩
  intro he j hj k hk hk' e hem
  obtain ⟨o,s,t,p,rfl,heq,_⟩ := hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj heq.symm)
  have hg : M.D (C.port b (i+1)) - M.D (C.inside (C.loc b i) s) =
      C.fee a * M.sep.outer.score b.2.val := M.sep.delta b i hi
  have hf : 0 < C.fee a := by unfold Config.fee; positivity
  obtain ⟨_,_,he'⟩ := M.sep.outer.strict b.2.property
  rw [hg,Nat.cast_one,one_mul] at he
  have hd := he' (mul_left_cancel₀ hf.ne' (he.trans (mul_one _).symm))
  obtain ⟨rfl,rfl⟩ := C.vertex_unique hj.1 hi.le
    (C.copy_unique hj.2 (C.in_copy _ _)) (Subtype.ext hd.symm)
  have : k = j := by omega
  subst k
  exact List.mem_append_right _ (List.mem_toFinset.mp (hb.symm ▸ hem))

theorem force {p : C.product.Walk u v} {b : Bool} (h : C.Pieces a p b) (hb : b = false) :
    ∃ k, Forced M u v p.edges k := by
  induction h with
  | stop hu => exact ⟨0,M.stationary (C.inCopy_nil (C.mark_core hu)) hu,by intros;omega⟩
  | quiet h hp _ ih =>
    obtain ⟨k,hk⟩ := step M h.2.1 hp
    obtain ⟨l,hl⟩ := ih hb
    rw [Walk.edges_append]
    exact ⟨_,combine M hk hl⟩
  | costly => contradiction

variable (p : C.product.Walk (C.pair a).1 (C.pair a).2)
include M

theorem all_chains (hg : 0 < g) (hp : p.IsPath) (h : p.length ≤ C.reference a) :
    ∀ i < len C.ho a, ∀ e ∈ C.chain a i, e ∈ p.edges := by
  obtain ⟨_,hh,_⟩ := C.decomposition a p hp
  obtain ⟨b,hb⟩ := C.pieces a hh
  have hf : b = false := by
    cases b
    · rfl
    · have := M.lemma17 p hb;omega
  obtain ⟨k,hk⟩ := force M hb hf
  have ht := hk.1.actual
  rw [show M.Φ (C.pair a).1 = M.Φ (C.pair a).2 by rfl,sub_self,add_zero,Walk.length_edges] at ht
  have he : M.D (C.pair a).2 - M.D (C.pair a).1 = k*C.fee a := by
    have hs := hk.1.progress
    rw [M.start,M.finish] at hs ⊢
    linarith only [hs,ht,show (p.length:ℝ) ≤ C.reference a by exact_mod_cast h]
  have hl := he
  rw [M.start,sub_zero,show M.D (C.pair a).2 = len C.ho a * C.fee a from M.sep.total] at hl
  have hr : len C.ho a = k := by
    exact_mod_cast mul_right_cancel₀ (show (C.fee a) ≠ 0 by unfold Config.fee;positivity) hl
  intro i hi
  exact hk.2 he 0 ⟨Nat.zero_le _,C.in_copy ..⟩ i (Nat.zero_le _) (by omega)

theorem all_blocks (hg : 0 < g) (h : p.length ≤ C.reference a) :
    ∀ i < len C.ho a, ∀ e ∈ C.block a i, e ∈ p.edges := by
  let H := fromEdgeSet p.edgeSet
  have hs : H.edgeSet = p.edgeSet := by
    rw [show H = fromEdgeSet p.edgeSet from rfl,edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun he => he.1,fun he => ⟨he,C.product.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩⟩
  have hl : H ≤ C.product := by
    intro u v he
    exact p.adj_of_mem_edges ((fromEdgeSet_adj ..).mp he).1
  have ht : ∀ e ∈ p.edges, e ∈ H.edgeSet := by rw [hs];exact fun _ h' => h'
  let q := p.transfer H ht
  have he : q.length = p.length := Walk.length_transfer ..
  have ha := M.sep.prices.short H hl q (by omega)
  have hb := C.aligned_gap a H ha
  intro i hi e hem
  by_contra hn
  have hm : i ∈ C.absent a H := mem_filter.mpr ⟨mem_range.mpr hi,by
    intro hsub
    have hx := hsub hem
    have mem (G : SimpleGraph C.Node) : e ∈ edges G → e ∈ G.edgeSet := by rw [edges,mem_edgeFinset];exact id
    replace hx := mem H hx
    rw [hs] at hx
    exact hn hx⟩
  have := card_pos.mpr ⟨_,hm⟩
  omega

theorem unique (hg : 0 < g) (h : p.length ≤ (C.path a).length) : p = C.path a := by
  have hp : p.IsPath := by
    obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
    apply Walk.isPath_of_length_eq_dist
    exact le_antisymm (h.trans ((C.shortest M.sep.prices q).trans_eq hq)) (dist_le p)
  rw [(C.path_spec a).1] at h
  symm
  apply path_eq _ _ (C.simple M.sep.prices) hp
  intro e he
  have hh := List.mem_toFinset.mpr he
  rw [(C.path_spec a).2] at hh
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hh
  exact (mem_union.mp hm).elim (all_blocks M p hg h i (mem_range.mp hi) e)
    (all_chains M p hg hp h i (mem_range.mp hi) e)

omit M in
theorem composed_unique {P : Unlayered.Pairwise.Param} (R : Round.Setup P)
    {n : ℕ} (hn : 4*R.ro ≤ n) (d : (R.config hn).Demand)
    (q : (R.config hn).pruned.Walk ((R.config hn).livePair d).1 ((R.config hn).livePair d).2)
    (h : q.length ≤ ((R.config hn).livePath d).length) : q = (R.config hn).livePath d := by
  let C := R.config hn
  let f : C.pruned →g C.product := (Embedding.induce C.active).toHom
  apply Walk.map_injective_of_injective (f := f) Subtype.val_injective
  erw [C.lift_back d]
  apply unique (R.costs hn d) _ R.dp
  erw [Walk.length_map,← C.lift_back d,Walk.length_map]
  exact h
end
end Unlayered.ComposedUnique
