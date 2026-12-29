import UniqueShortestPaths.Shadow
import UniqueShortestPaths.Trivial
import UniqueShortestPaths.Geometry
import UniqueShortestPaths.Replacement
import UniqueShortestPaths.Reduction

/-! Lemma 4.5. Assign each used arc the cost of the unique shortest
path between its images. Only distances on prescribed segments are
needed, so the witness may have arbitrary real edge weights. -/
noncomputable section
namespace UniqueShortestPaths
open List
open scoped Classical
variable {U V I J : Type*} [Fintype V] [Fintype U] {E : Set (Arc V)}
    {w : Vector V} {S : I → Path V} {P : J → Path U} {f : U → V}
namespace Shadow

def between (E : Set (Arc V)) (w : Vector V) (a b : V) (q : Path V) :=
  q.Optimal E w ∧ q.source = a ∧ q.target = b

def distance (E : Set (Arc V)) (w : Vector V) (a b : V) : ℝ :=
  if h : ∃ q, between E w a b q then h.choose.cost w else 0

def lengths (E : Set (Arc V)) (w : Vector V) (f : U → V) : Vector U :=
  fun e => distance E w (f e.val.1) (f e.val.2)

theorem length_eq {a b : U} (hab : a ≠ b) {q : Path V} (h : between E w (f a) (f b) q) :
    edge a b ⬝ᵥ lengths E w f = q.cost w := by
  have he : ∃ r, between E w (f a) (f b) r := ⟨q,h⟩
  have hr := he.choose_spec
  have eq := hr.1.unique h.1 (hr.2.1.trans h.2.1.symm) (hr.2.2.trans h.2.2.symm)
  have d : distance E w (f a) (f b) = q.cost w := by
    unfold distance
    split
    · exact congrArg (Path.cost w) eq
    · contradiction
  simp [edge,hab,dotProduct,Pi.single_apply,lengths,d]

omit [Fintype U] in
theorem optimal_link (hw : Realizes S E w) (hs : ShadowSafe (Set.range P) S f)
    {a b : U} (he : AdjacentIn (Set.range P) a b) :
    ∃ q, between E w (f a) (f b) q := by
  obtain ⟨p,hp,h⟩ := he
  obtain ⟨i,hi⟩ := shrink (mapped hs hp) h.sublist
  obtain ⟨l,m,r,hm,_,ha,hb⟩ := clip hi (by simp)
  obtain ⟨q,rfl⟩ := asPath (show m ≠ [] by intro h; simp [h] at ha)
  rw [(ends q).1] at ha
  rw [(ends q).2] at hb
  exact ⟨q,Path.Optimal.segment (hw i) ⟨l,r,hm.symm⟩,Option.some.inj ha,Option.some.inj hb⟩

theorem join_cost {p q : Path V} (hp : p.Walk E) (hq : q.Walk E) (he : p.target = q.source)
    (w : Vector V) : (q.join p).cost w = p.cost w + q.cost w := by
  rw [Path.cost_flow,Path.cost_flow,Path.cost_flow,(Path.join_spec hp.1 hq.1 he).2.2.2.1,
    add_dotProduct]

/-- Expand a subsequence inside a given optimal path. -/
theorem along_word {p : Path U} {q : Path V} (ho : q.Optimal E w)
    (hp : p.Proper) (h : p.nodes.map f <+ q.nodes) :
    ∃ r : Path V, r.nodes <:+: q.nodes ∧ r.source = f p.source ∧ r.target = f p.target ∧
      p.cost (lengths E w f) = r.cost w := by
  suffices ∀ l : List V, p.nodes.map f <+ l → l <:+: q.nodes →
      ∃ r : Path V, r.nodes <:+: l ∧ r.source = f p.source ∧ r.target = f p.target ∧
        p.cost (lengths E w f) = r.cost w from this _ h (infix_refl _)
  clear h
  induction p with
  | last a =>
    intro l hl _
    obtain ⟨u,v,he⟩ := append_of_mem (hl.subset (show f a ∈ _ by simp [Path.nodes]))
    exact ⟨Path.last (f a),⟨u,v,by simp [Path.nodes,he]⟩,rfl,rfl,rfl⟩
  | step a p ih =>
    intro l hl hq
    obtain ⟨m,n,rfl,ha,hn⟩ := cons_sublist_iff.mp hl
    obtain ⟨u,v,rfl⟩ := append_of_mem ha
    obtain ⟨r,⟨x,y,hr⟩,rs,rt,rc⟩ := ih hp.2 n hn
      ((show n <:+: (u ++ f a :: v) ++ n from ⟨u ++ f a :: v,[],by simp⟩).trans hq)
    subst n
    let L := f a :: (v ++ x)
    obtain ⟨t,ht⟩ := asPath (show L ++ [r.source] ≠ [] by simp [L])
    have ts : t.source = f a := by
      have := (ends t).1; rw [← ht] at this; exact Option.some.inj this.symm
    have tt : t.target = r.source := by
      have := (ends t).2; rw [← ht,getLast?_append] at this; exact Option.some.inj this.symm
    have hj : (r.join t).nodes = L ++ r.nodes := by
      rw [Path.join_nodes _ _ tt,← ht,append_assoc]
      exact congrArg (List.append L) (by cases r <;> rfl)
    have hseg : (r.join t).nodes <:+: (u ++ f a :: v) ++ (x ++ r.nodes ++ y) :=
      ⟨u,y,by simp [hj,L]⟩
    have hwalk := (ho.segment (hseg.trans hq)).1
    obtain ⟨wt,wr⟩ := (Path.join_walk tt).mp hwalk
    obtain ⟨h1,h2,_⟩ := Path.join_spec wt.1 wr.1 tt
    have ot := ho.segment ((show t.nodes <:+: (r.join t).nodes from
      ⟨[],r.nodes.tail,by rw [Path.join_nodes _ _ tt,nil_append]⟩).trans (hseg.trans hq))
    refine ⟨_,hseg,h1.trans ts,h2.trans rt,?_⟩
    rw [Path.cost,rc,join_cost wt wr tt,length_eq hp.1 (q := t) (f := f)
      (E := E) (w := w) ⟨ot,ts,tt.trans rs⟩]

theorem arbitrary {p : Path U} (hw : Realizes S E w) (hs : ShadowSafe (Set.range P) S f)
    (hp : p.Walk (used P)) :
    p.nodes.IsChain (AdjacentIn (Set.range P)) ∧
    ∃ r : Path V, r.Walk E ∧ r.source = f p.source ∧ r.target = f p.target ∧
      p.nodes.map f <+ r.nodes ∧ p.cost (lengths E w f) = r.cost w := by
  induction p with
  | last a =>
    exact ⟨by simp [Path.nodes],Path.last (f a),⟨trivial,by simp [Path.flow]⟩,
      rfl,rfl,Sublist.refl _,rfl⟩
  | step a p ih =>
    have ha := hp.1.1
    obtain ⟨j,hj⟩ := hp.2 _ (Path.flow_head ha)
    have hed : AdjacentIn (Set.range P) a p.source :=
      ⟨P j,Set.mem_range_self j,Path.arc_segment hj⟩
    obtain ⟨t,ot,ts,tt⟩ := optimal_link hw hs hed
    obtain ⟨hc,r,hr,rs,rt,hsub,rc⟩ := ih ((Path.walk_step _ _ _).mp hp).2
    have hchain : (Path.step a p).nodes.IsChain (AdjacentIn (Set.range P)) := by
      cases p <;> exact isChain_cons_cons.mpr ⟨hed,hc⟩
    have he := tt.trans rs.symm
    obtain ⟨h1,h2,_⟩ := Path.join_spec ot.1.1 hr.1 he
    refine ⟨hchain,r.join t,(Path.join_walk he).mpr ⟨ot.1,hr⟩,h1.trans ts,h2.trans rt,?_,?_⟩
    · rw [Path.join_suffix]
      have ht : f a ∈ t.nodes.dropLast := by
        cases t with
        | last z =>
          have bad := show f a = f p.source from ts.symm.trans tt
          obtain ⟨i,hi⟩ := shrink (mapped hs (Set.mem_range_self j))
            (Path.arc_segment hj).sublist
          have hh := hi.nodup (strong_regular (show Strong S from ⟨E,w,hw⟩) |>.1 i)
          change [f a,f p.source].Nodup at hh
          simp [bad] at hh
        | step x q => rw [← ts]; simp [Path.nodes,dropLast_cons_of_ne_nil q.nodes_ne_nil,Path.source]
      exact cons_sublist_iff.mpr ⟨_,_,rfl,ht,hsub⟩
    rw [Path.cost,rc,join_cost ot.1 hr he,length_eq ha (q := t) (f := f)
      (E := E) (w := w) ⟨ot,ts,tt⟩]

end Shadow

theorem lemma_4_5 (hs : ShadowSafe (Set.range P) S f) (hn : ¬ Strong P) : ¬ Strong S := by
  rintro ⟨E,w,hw⟩
  apply hn
  refine ⟨used P,Shadow.lengths E w f,fun i => ?_⟩
  obtain ⟨j,hj⟩ := Shadow.mapped hs (Set.mem_range_self i)
  have simple : (P i).Simple :=
    (hj.nodup (strong_regular (show Strong S from ⟨E,w,hw⟩) |>.1 j)).of_map _
  have proper := Path.simple_proper simple
  obtain ⟨r,hseg,rs,rt,rc⟩ := Shadow.along_word (Path.Optimal.segment (hw j)
    (List.infix_refl (S j).nodes)) proper hj
  have ho := Path.Optimal.segment (hw j) hseg
  refine ⟨⟨proper,fun _ h => ⟨i,h⟩⟩,?_⟩
  intro q hq qs qt hd
  obtain ⟨hc,t,ht,ts,tt,hsub,tc⟩ := Shadow.arbitrary hw hs hq
  rw [rc,tc]
  apply ho.2 t ht (by rw [ts,rs,qs]) (by rw [tt,rt,qt])
  rintro rfl
  apply hd
  apply Path.nodes_inj
  symm
  exact (hs _ (Set.mem_range_self i) q.nodes
    (by rw [(Shadow.ends q).1,(Shadow.ends _).1,qs])
    (by rw [(Shadow.ends q).2,(Shadow.ends _).2,qt]) hc).mp
      ⟨j,hsub.trans hseg.sublist⟩

end UniqueShortestPaths
end

/-! The directed shadow-safe forbidden-surface test in Theorem 4.6. -/
noncomputable section
namespace UniqueShortestPaths
open Set Surface
open scoped Classical
universe u v w
variable {J U K V : Type*} {P : J → Path U} {S : K → Path V} {f : U → V}

theorem Shadow.change_target {L : Type*} {R : L → Path V}
    (hs : ∀ j, (S j).Simple) (hc : Consistent S) (h : ShadowSafe (range P) R f)
    (hi : imagePaths P f ⊆ range R) (hr : range R ⊆ range S) :
    ShadowSafe (range P) S f := by
  rintro _ ⟨i,rfl⟩ q hx hy hw
  obtain ⟨l,hl⟩ := hi (mem_range_self i)
  change R l = (P i).relabel f at hl
  obtain ⟨k,hk⟩ := hr (mem_range_self l)
  constructor
  · rintro ⟨j,hj⟩
    have hn : q ≠ [] := by intro he; simp [he,(ends _).1] at hx
    obtain ⟨a,b,c,hb,hsub,he,ht⟩ := clip hj (by simpa)
    have hbk : b = (S k).nodes :=
      interval hs hc (show b <:+: (S j).nodes from ⟨a,c,hb.symm⟩) (List.infix_refl _)
        (by simp [he,hx,hk,hl]) (by simp [ht,hy,hk,hl])
        (by intro e; simp [e,hn] at hsub)
    exact (h _ (mem_range_self i) _ hx hy hw).mp ⟨l,by rwa [hbk,hk] at hsub⟩
  rintro rfl
  exact ⟨k,by rw [hk,hl,Path.relabel_nodes]⟩

variable {I : Type u} {W : Type v} [Fintype I] [Fintype W] {R : I → Path W}

def AvoidsShadows (R : I → Path W) :=
  ∀ (K U E X : Type w) [TopologicalSpace X] (A B : K → Path U) (d : Decomposition K U E X),
    d.Directed A B → range A ≠ range B → ∀ f : U → W, ¬ ShadowSafe (range A) R f

theorem directed_4_6 (R : I → Path W) :
    Strong R ↔ (∀ i, (R i).Simple) ∧ Consistent R ∧ AvoidsShadows.{u,v,max u v} R := by
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular h
    refine ⟨hs,hc,?_⟩
    intro K U E X _ A B d ho hd f hsafe
    let _ := d.hausdorff
    let _ := d.finite.2.1
    let _ := Fintype.ofFinite U
    exact lemma_4_5 hsafe
      (fun hA => geometry_1_8 d ho hd (.inl .refl) ((strong_range A).mpr hA)) h
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  let L := {i : I // 3 ≤ (R i).nodes.length}
  let T := fun i : L => R i.val
  have sub : range T ⊆ range R := by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩
  have hT : ¬ Strong T := by
    intro ht
    apply hn
    apply (Reduction.discard_short hs hc).mpr
    apply theorem_1_4 ((strong_range T).mpr ht)
    apply Subsystem.refl.subset
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨U,g,f,hd,hi,_,_,_,_,hsafe⟩ := simple_obstruction
    (S := T) (fun i => hs i.val) (fun i j => hc i.val j.val) (fun i => i.property) hT
  have h := g.ordered_surface
  exact ha g.Faces g.Vertices (Dart g.P) g.Space _ _ (g.cells.asDecomposition h.1)
    (g.cells.recover h) hd f (Shadow.change_target hs hc hsafe hi sub)

end UniqueShortestPaths
end

/-! Size descent for Definition 1.3 on sets of words. A split is
strict because (a+b-1)^2 > a^2+b^2 when a,b ≥ 2. Deletion may
collapse equal words: count the image only once. -/
noncomputable section
namespace UniqueShortestPaths.Minimal
open Finset
open scoped Classical
variable {U V W J : Type*} {A B : Set (Path U)}

def size (S : Set (Path U)) : ℕ :=
  if h : S.Finite then ∑ l ∈ h.toFinset.image Path.nodes, l.length ^ 2 else 0

theorem formula (h : A.Finite) : size A = ∑ p ∈ h.toFinset, p.nodes.length ^ 2 := by
  unfold size
  rw [dite_eq_left h,sum_image (fun _ _ _ _ e => Path.nodes_inj e)]

theorem add (h : A.Finite) (p : Path U) : size (insert p A) ≤ p.nodes.length ^ 2 + size A := by
  by_cases hp : p ∈ A
  · rw [Set.insert_eq_of_mem hp]
    omega
  rw [formula (h.insert p),formula h,
    show (h.insert p).toFinset = insert p h.toFinset by ext; simp,
    sum_insert (by simpa)]

theorem remove (h : A.Finite) {p : Path U} (hp : p ∈ A) :
    size (A \ {p}) + p.nodes.length ^ 2 = size A := by
  have hf := h.subset (show A \ {p} ⊆ A from Set.sdiff_subset)
  rw [formula hf,formula h,
    show hf.toFinset = h.toFinset.erase p by ext; simp [and_comm],
    sum_erase_add _ _ (by simpa)]

theorem subset (h : A.Finite) (hb : B ⊆ A) : size B ≤ size A := by
  rw [formula (h.subset hb),formula h]
  exact sum_le_sum_of_subset (fun _ hi => by simpa using hb ((h.subset hb).mem_toFinset.mp hi))

theorem image_le {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (w : β → ℕ) :
    ∑ x ∈ s.image f, w x ≤ ∑ x ∈ s, w (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]; omega
    rw [sum_insert h]
    omega

def drop (A : Set (Path U)) (v : U) :=
  {q : Path U | ∃ p ∈ A, Path.omitNode v p = q.nodes}

theorem delete (h : A.Finite) (v : U) :
    (drop A v).Finite ∧ (drop A v = A ∨ size (drop A v) < size A) := by
  have sub : Path.nodes '' drop A v ⊆ Path.omitNode v '' A := by
    rintro _ ⟨q,⟨p,hp,eq⟩,rfl⟩
    exact ⟨p,hp,eq⟩
  have hf := ((h.image _).subset sub).of_finite_image
    (show Set.InjOn Path.nodes (drop A v) from fun _ _ _ _ e => Path.nodes_inj e)
  refine ⟨hf,?_⟩
  by_cases he : ∀ p ∈ A, Path.omitNode v p = p.nodes
  · left
    ext q
    constructor
    · rintro ⟨p,hp,hq⟩
      exact (Path.nodes_inj ((he p hp).symm.trans hq)) ▸ hp
    exact fun hq => ⟨q,hq,he q hq⟩
  push Not at he
  obtain ⟨p,hp,hn⟩ := he
  right
  rw [formula h,size,dite_eq_left hf]
  apply lt_of_le_of_lt (b := ∑ l ∈ h.toFinset.image (Path.omitNode v), l.length ^ 2)
  · apply sum_le_sum_of_subset
    intro l hl
    simp only [mem_image,Set.Finite.mem_toFinset] at hl ⊢
    exact sub hl
  refine lt_of_le_of_lt (image_le h.toFinset (Path.omitNode v) (fun l : List U => l.length ^ 2)) ?_
  refine sum_lt_sum (fun q _ => ?_) ⟨p,h.mem_toFinset.mpr hp,?_⟩
  · exact Nat.pow_le_pow_left (List.filter_sublist.length_le) _
  have hlt : (Path.omitNode v p).length < p.nodes.length :=
    lt_of_not_ge fun e => hn (List.filter_sublist.eq_of_length_le e)
  nlinarith

theorem descend (h : A.Finite) (hb : Subsystem A B) :
    B.Finite ∧ (B = A ∨ size B < size A) := by
  induction hb with
  | refl => exact ⟨h,Or.inl rfl⟩
  | @subset S T _ ht ih =>
    obtain ⟨hf,hi⟩ := ih
    refine ⟨hf.subset ht,?_⟩
    by_cases he : S ⊆ T
    · rwa [Set.Subset.antisymm ht he]
    obtain ⟨p,hp,hn⟩ := Set.not_subset.mp he
    have hsub : T ⊆ S \ {p} := fun q hq => ⟨ht hq,fun eq => hn ((show q = p from eq) ▸ hq)⟩
    have hs := subset (hf.subset Set.sdiff_subset) hsub
    have hr := remove hf hp
    have hp' := List.length_pos_of_ne_nil p.nodes_ne_nil
    right
    rcases hi with rfl|hi <;> nlinarith
  | @split S p q r _ hr he hj hl hk ih =>
    obtain ⟨hf,hi⟩ := ih
    have ht := hf.subset (show S \ {r} ⊆ S from Set.sdiff_subset)
    refine ⟨(ht.insert q).insert p,Or.inr ?_⟩
    have hm := add (ht.insert q) p
    have hn := add ht q
    have hs := remove hf hr
    have len : r.nodes.length + 1 = p.nodes.length + q.nodes.length := by
      rw [← hj,Path.join_nodes p q he,List.length_append,List.length_tail]
      omega
    have strict : p.nodes.length ^ 2 + q.nodes.length ^ 2 < r.nodes.length ^ 2 := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p.nodes.length from hl)
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q.nodes.length from hk)
      rw [show r.nodes.length = 3+a+b by omega,ha,hb]
      nlinarith
    rcases hi with rfl|hi <;> omega
  | delete v _ ih =>
    obtain ⟨hf,hi⟩ := ih
    obtain ⟨ht,hv⟩ := delete hf v
    refine ⟨ht,?_⟩
    change drop _ v = _ ∨ size (drop _ v) < _
    rcases hv with hv|hv
    · rwa [hv]
    right; rcases hi with rfl|hi <;> omega

theorem embedding {A : Set (Path U)} (h : A.Finite) (k : U ↪ V) :
    size ((fun p : Path U => p.relabel k) '' A) = size A := by
  let f := fun p : Path U => p.relabel k
  have hi : Function.Injective f := by
    intro a b he
    apply Path.nodes_inj
    apply List.map_injective_iff.mpr k.injective
    rw [← Path.relabel_nodes,← Path.relabel_nodes]; exact congrArg Path.nodes he
  rw [formula (h.image f),formula h,
    show (h.image f).toFinset = h.toFinset.image f by ext; simp,
    Finset.sum_image hi.injOn]
  simp [f]

end UniqueShortestPaths.Minimal
end

/-! Minimality is tested against every embedded smaller surface.
An embedding into the ambient vertex type allows the smaller
presentation to omit the vertices lost under deletion. -/
noncomputable section
namespace UniqueShortestPaths
open Set Surface UniqueShortestPaths.Minimal
open scoped Classical
universe u v w
variable {I : Type u} {W : Type v} {S : I → Path W}

def Smaller (T : Set (Path W)) :=
  ∃ (J U E X : Type w) (_ : TopologicalSpace X) (A B : J → Path U)
    (d : Decomposition J U E X) (k : U ↪ W),
    d.Directed A B ∧ range A ≠ range B ∧
    Subsystem T (imagePaths A k) ∧ (imagePaths A k ≠ T ∨ ¬ Function.Surjective k)

def obstructionSize (S : I → Path W) (n : ℕ) :=
  ∃ (J U E X : Type w) (_ : TopologicalSpace X) (A B : J → Path U)
    (d : Decomposition J U E X) (f : U → W),
    d.Directed A B ∧ range A ≠ range B ∧
    ShadowSafe (range A) S f ∧ size (range A) + Nat.card U = n

theorem minimal_shadow (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    (h : ¬ AvoidsShadows.{u,v,w} S) :
    ∃ (J U E X : Type w) (_ : TopologicalSpace X) (A B : J → Path U)
    (d : Decomposition J U E X) (f : U → W),
    d.Directed A B ∧ range A ≠ range B ∧
    ShadowSafe (range A) S f ∧ ¬ Smaller.{w,w} (range A) := by
  have hx : ∃ n, obstructionSize.{u,v,w} S n := by
    by_contra hn
    exact h fun J U E X inst A B d ho hd f ha =>
      hn ⟨_,J,U,E,X,inst,A,B,d,f,ho,hd,ha,rfl⟩
  obtain ⟨J,U,E,X,inst,A,B,d,f,ho,hd,ha,he⟩ := Nat.find_spec hx
  refine ⟨J,U,E,X,inst,A,B,d,f,ho,hd,ha,?_⟩
  rintro ⟨K,Z,D,Y,top,P,Q,c,k,hp,hq,ht,hn⟩
  have hr := lemma_4_4 hs hc ha ht
  have safe : ShadowSafe (range P) S (f ∘ k) :=
    Shadow.through hr (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
      (fun _ _ _ _ _ eq => k.injective eq)
  have hmin : Nat.find hx ≤ size (range P) + Nat.card Z :=
    Nat.find_min' hx ⟨K,Z,D,Y,top,P,Q,c,f ∘ k,hp,hq,safe,rfl⟩
  let _ := d.hausdorff
  let _ := c.hausdorff
  let _ := d.finite.1
  let _ := c.finite.1
  let _ := d.finite.2.1
  let _ := c.finite.2.1
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite Z
  have hlt := (Minimal.descend (finite_range A) ht).2
  have eq : imagePaths P k = (fun p : Path Z => p.relabel k) '' range P :=
    Set.range_comp (fun p : Path Z => p.relabel k) P
  have hm : size (imagePaths P k) = size (range P) := by
    rw [eq,Minimal.embedding (finite_range P) k]
  have hcard : Nat.card Z ≤ Nat.card U := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective k k.injective
  rcases hlt with heq|hlt
  · have hn' := hn.resolve_left (not_not.mpr heq)
    have hsmall : Nat.card Z < Nat.card U := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective k k.injective hn'
    rw [heq] at hm
    omega
  omega

/-- Theorem 4.6, directed case, including the minimality clause.
A strict loss of ambient vertices counts even when the paths are unchanged. -/
theorem directed_4_6_minimal [Fintype W] [Fintype I] (R : I → Path W) :
    Strong R ↔ (∀ i, (R i).Simple) ∧ Consistent R ∧
      ∀ (J U E X : Type (max u v)) [TopologicalSpace X] (A B : J → Path U)
        (d : Decomposition J U E X), d.Directed A B → range A ≠ range B →
        ¬ Smaller.{max u v,max u v} (range A) →
        ∀ f : U → W, ¬ ShadowSafe (range A) R f := by
  rw [directed_4_6]
  refine and_congr_right fun hs => and_congr_right fun hc => ?_
  constructor
  · exact fun ha J U E X _ A B d ho hd _ f => ha J U E X A B d ho hd f
  intro ha
  by_contra h
  obtain ⟨J,U,E,X,inst,A,B,d,f,ho,hd,hf,hm⟩ := minimal_shadow hs hc h
  exact ha J U E X A B d ho hd hm f hf

end UniqueShortestPaths
end
