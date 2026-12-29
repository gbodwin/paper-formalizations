import UniqueShortestPaths.Subsystem

/-! Definition 4.1 and Lemma 4.4. All walks are nonempty lists,
and inclusion in a shadow is *subsequence* inclusion. -/
noncomputable section
namespace UniqueShortestPaths
open List
open scoped Classical
variable {U V I : Type*}

def AdjacentIn (T : Set (Path U)) (a b : U) : Prop :=
  ∃ p ∈ T, [a,b] <:+: p.nodes

def InShadow (S : I → Path V) (f : U → V) (w : List U) : Prop :=
  ∃ i, w.map f <+ (S i).nodes

def ShadowSafe (T : Set (Path U)) (S : I → Path V) (f : U → V) : Prop :=
  ∀ p ∈ T, ∀ q : List U, q.head? = p.nodes.head? → q.getLast? = p.nodes.getLast? →
    q.IsChain (AdjacentIn T) → (InShadow S f q ↔ p.nodes = q)

namespace Shadow
variable {T A : Set (Path U)} {S : I → Path V} {f : U → V}
  {l r x y z : List U}

theorem clip (h : l <+ r) (hn : l ≠ []) :
    ∃ a b c : List U, r = a ++ b ++ c ∧ l <+ b ∧
      b.head? = l.head? ∧ b.getLast? = l.getLast? := by
  induction l generalizing r with
  | nil => contradiction
  | cons u l ih =>
    obtain ⟨m,n,rfl,hu,hh⟩ := cons_sublist_iff.mp h
    obtain ⟨s,t,he⟩ := append_of_mem hu
    subst m
    cases l with
    | nil => exact ⟨s,[u],t ++ n,by simp,Sublist.refl _,rfl,rfl⟩
    | cons v l =>
      obtain ⟨a,b,c,rfl,hb,_,hl⟩ := ih hh (by simp)
      have hn : b ≠ [] := by intro e; simp [e] at hb
      refine ⟨s,u :: (t ++ a ++ b),c,by simp,?_,rfl,?_⟩
      · exact (hb.trans (sublist_append_right _ _)).cons_cons _
      · rw [getLast?_cons,getLast?_append_of_ne_nil _ hn,hl]
        rfl

theorem trim {keep : U → Bool} (h : r.filter keep = l) (hn : l ≠ []) :
    ∃ a b c : List U, r = a ++ b ++ c ∧ b.filter keep = l ∧
      b.head? = l.head? ∧ b.getLast? = l.getLast? ∧ a.filter keep = [] := by
  induction l generalizing r with
  | nil => contradiction
  | cons u l ih =>
    obtain ⟨s,t,rfl,hs,hu,ht⟩ := filter_eq_cons_iff.mp h
    have hz : s.filter keep = [] := filter_eq_nil_iff.mpr hs
    cases l with
    | nil => exact ⟨s,[u],t,by simp,by simp [hu],rfl,rfl,hz⟩
    | cons v l =>
      obtain ⟨a,b,c,rfl,hb,_,hl,ha⟩ := ih ht (by simp)
      have hn : b ≠ [] := by intro e; simp [e] at hb
      refine ⟨s,u :: (a ++ b),c,by simp,by simp [hu,ha,hb],rfl,?_,hz⟩
      rw [getLast?_cons,getLast?_append_of_ne_nil _ hn,hl]
      rfl

theorem asPath (hn : l ≠ []) : ∃ p : Path U, l = p.nodes := by
  let a := l.getLast hn
  exact ⟨Path.ending a l.dropLast,by rw [(Path.ending_spec _ _).1,dropLast_append_getLast hn]⟩

theorem ends (p : Path U) :
    p.nodes.head? = some p.source ∧ p.nodes.getLast? = some p.target := by
  induction p with
  | last a => simp [Path.nodes,Path.source,Path.target]
  | step a p ih => exact ⟨rfl,by rw [Path.nodes,getLast?_cons,ih.2]; rfl⟩

theorem one {p : Path U} (hn : p.Simple) (he : p.source = p.target) :
    p.nodes = [p.source] := by
  cases p with
  | last => rfl
  | step a p =>
    have h := (nodup_cons.mp hn).1
    change a = p.target at he
    exact (h (he.symm ▸ p.target_mem)).elim

theorem interval (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    {i j : I} {a b : List V} (ha : a <:+: (S i).nodes) (hb : b <:+: (S j).nodes)
    (hx : a.head? = b.head?) (hy : a.getLast? = b.getLast?) (hn : a ≠ []) : a = b := by
  obtain ⟨p,rfl⟩ := asPath hn
  have hm : b ≠ [] := by intro e; simp [e,(ends p).1] at hx
  obtain ⟨q,rfl⟩ := asPath hm
  rw [(ends p).1,(ends q).1] at hx
  rw [(ends p).2,(ends q).2] at hy
  have e := Option.some.inj hx
  have d := Option.some.inj hy
  by_cases h : p.source = p.target
  · rw [one (ha.sublist.nodup (hs i)) h,one (hb.sublist.nodup (hs j)) (e.symm.trans (h.trans d)),e]
  exact congrArg Path.nodes (hc i j p q ha hb e d h)

theorem replace (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    {i : I} (h : (x ++ l ++ y).map f <+ (S i).nodes) (hn : l ≠ [])
    (hr : InShadow S f r) (hx : r.head? = l.head?) (hy : r.getLast? = l.getLast?) :
    (x ++ r ++ y).map f <+ (S i).nodes := by
  obtain ⟨j,hj⟩ := hr
  have hrn : r ≠ [] := by intro e; subst r; cases l with | nil => contradiction | cons => contradiction
  rw [map_append,map_append] at h ⊢
  obtain ⟨u,v,hi,hu,hv⟩ := append_sublist_iff.mp h
  obtain ⟨m,n,rfl,hm,hn'⟩ := append_sublist_iff.mp hu
  obtain ⟨a,b,c,hb,_,hb₁,hb₂⟩ := clip hn' (by simpa)
  obtain ⟨d,e,g,he,hr',he₁,he₂⟩ := clip hj (by simpa)
  have hb' : b <:+: (S i).nodes := ⟨m ++ a,c ++ v,by simp [hi,hb]⟩
  have hen : e ≠ [] := by intro hz; simp [hz,hrn] at hr'
  have eq := interval hs hc (show e <:+: (S j).nodes from ⟨d,g,he.symm⟩) hb'
    (by simp [he₁,hb₁,hx]) (by simp [he₂,hb₂,hy]) hen
  rw [eq] at hr'
  rw [hi]
  exact (hm.append (hr'.trans (show b <:+: n from ⟨a,c,hb.symm⟩).sublist)).append hv

theorem prescribed {p : Path U} (hp : p ∈ T) : p.nodes.IsChain (AdjacentIn T) := by
  apply isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b l r eq
  exact ⟨p,hp,l,r,by simp [eq]⟩

theorem mapped (h : ShadowSafe T S f) {p : Path U} (hp : p ∈ T) :
    InShadow S f p.nodes := (h p hp _ rfl rfl (prescribed hp)).mpr rfl

theorem shrink (h : InShadow S f r) (hl : l <+ r) : InShadow S f l := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,(hl.map f).trans hi⟩

theorem chain_change {R : U → U → Prop} (h : (x ++ l ++ y).IsChain R)
    (hr : r.IsChain R) (hx : r.head? = l.head?) (hy : r.getLast? = l.getLast?) :
    (x ++ r ++ y).IsChain R := by
  simp only [isChain_append,getLast?_append] at h ⊢
  exact ⟨⟨h.1.1,hr,by rw [hx]; exact h.1.2.2⟩,h.2.1,by rw [hy]; exact h.2.2⟩

theorem segment (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    (h : ShadowSafe T S f) {p : Path U} (hp : p ∈ T)
    (hl : l <:+: p.nodes) (hn : l ≠ []) (hx : r.head? = l.head?)
    (hy : r.getLast? = l.getLast?) (hw : r.IsChain (AdjacentIn T))
    (hr : InShadow S f r) : l = r := by
  obtain ⟨a,b,he⟩ := hl
  have hw' := prescribed hp
  rw [← he] at hw'
  obtain ⟨i,hi⟩ := mapped h hp
  rw [← he] at hi
  have h₁ : (a ++ r ++ b).head? = p.nodes.head? := by simp only [← he,head?_append,hx]
  have h₂ : (a ++ r ++ b).getLast? = p.nodes.getLast? := by simp only [← he,getLast?_append,hy]
  have eq := (h p hp _ h₁ h₂ (chain_change hw' hw hx hy)).mp
    ⟨i,replace hs hc hi hn hr hx hy⟩
  exact append_cancel_left (append_cancel_right (he.trans eq))

theorem slice (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    (h : ShadowSafe T S f) (hA : ∀ p ∈ A, ∃ q ∈ T, p.nodes <:+: q.nodes) :
    ShadowSafe A S f := by
  intro p hp l hx hy hw
  obtain ⟨q,hq,hl⟩ := hA p hp
  constructor
  · refine segment hs hc h hq hl p.nodes_ne_nil hx hy (hw.imp ?_)
    rintro a b ⟨t,ht,hab⟩
    obtain ⟨v,hv,hv'⟩ := hA t ht
    exact ⟨v,hv,hab.trans hv'⟩
  rintro rfl
  exact shrink (mapped h hq) hl.sublist

def project (T : Set (Path U)) (k : U → Bool) :=
  {q : Path U | ∃ p ∈ T, p.nodes.filter k = q.nodes}

variable {k : U → Bool}

theorem lift_interval {p : Path U} (hp : p ∈ project T k)
    (hl : l <:+: p.nodes) (hn : l ≠ []) :
    ∃ q ∈ T, ∃ w : List U, w <:+: q.nodes ∧ w.filter k = l ∧
      w.head? = l.head? ∧ w.getLast? = l.getLast? := by
  obtain ⟨q,hq,he⟩ := hp
  obtain ⟨a,b,hb⟩ := hl
  obtain ⟨m,n,hmn,hm,_⟩ := filter_eq_append_iff.mp (he.trans hb.symm)
  obtain ⟨u,v,rfl,_,hv⟩ := filter_eq_append_iff.mp hm
  obtain ⟨i,w,j,rfl,hk,hx,hy,_⟩ := trim hv hn
  exact ⟨q,hq,w,⟨u ++ i,j ++ n,by simp [hmn]⟩,hk,hx,hy⟩

theorem expand (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    (h : ShadowSafe T S f) (hw : l.IsChain (AdjacentIn (project T k)))
    (hl : InShadow S f l) (hk : l.filter k = l) :
    ∃ w : List U, w.IsChain (AdjacentIn T) ∧ w.filter k = l ∧
      w.head? = l.head? ∧ w.getLast? = l.getLast? ∧ InShadow S f w := by
  induction l with
  | nil => exact ⟨[],by simp,hk,rfl,rfl,hl⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨[a],by simp,hk,rfl,rfl,hl⟩
    | cons b l =>
      have hk' := filter_eq_self.mp hk
      have hb : (b :: l).filter k = b :: l := filter_eq_self.mpr
        (fun z hz => hk' z (mem_cons_of_mem _ hz))
      obtain ⟨⟨p,hp,hp'⟩,hw'⟩ := isChain_cons_cons.mp hw
      obtain ⟨t,ht,htk,htx,hty,hts⟩ := ih hw' (shrink hl ((Sublist.refl _).cons _)) hb
      obtain ⟨q,hq,w,hq',hwk,hwx,hwy⟩ := lift_interval hp hp' (by simp)
      obtain ⟨i,hi⟩ := hl
      have h₁ := replace hs hc (x := [a]) (y := []) (l := b :: l) (i := i)
        (by simpa) (by simp) hts htx hty
      obtain ⟨r,rfl⟩ := head?_eq_some_iff.mp (show t.head? = some b from htx)
      have h₂ := replace hs hc (x := []) (y := r) (l := [a,b]) (i := i)
        (by simpa using h₁) (by simp) (shrink (mapped h hq) hq'.sublist) hwx hwy
      have hbw : w.getLast? = some b := hwy
      have hbr : (b :: r).filter k = b :: l := htk
      have hkr : r.filter k = l := by simpa [hk' b (by simp)] using hbr
      obtain ⟨m,hm⟩ := getLast?_eq_some_iff.mp hbw
      refine ⟨w ++ r,?_,by simp [hwk,hkr],?_,?_,⟨i,by simpa using h₂⟩⟩
      · have ha := (prescribed hq).infix hq'
        rw [hm] at ha
        rw [hm,append_assoc,singleton_append]
        exact isChain_split.mpr ⟨ha,ht⟩
      · simp [head?_append,hwx]
      · rw [getLast?_append,hbw]
        rw [getLast?_cons,← hty]
        cases r <;> simp [getLast?_cons]

theorem projected (hs : ∀ i, (S i).Simple) (hc : Consistent S)
    (h : ShadowSafe T S f) (k : U → Bool) : ShadowSafe (project T k) S f := by
  intro p hp l hx hy hw
  obtain ⟨q,hq,w,hq',hwk,hwx,hwy⟩ := lift_interval hp (show p.nodes <:+: p.nodes from ⟨[],[],by simp⟩) p.nodes_ne_nil
  constructor
  · intro hl
    have hk : l.filter k = l := by
      apply filter_eq_self.mpr
      intro a ha
      cases l with
      | nil => contradiction
      | cons x l =>
        have haux : ∀ z, z ∈ p.nodes → k z = true := by
          intro z hz
          rw [← hwk] at hz
          exact (mem_filter.mp hz).2
        rcases mem_cons.mp ha with rfl|ha
        · exact haux _ (mem_of_mem_head? (by rw [← hx]; rfl))
        have haux' : ∀ y z, AdjacentIn (project T k) y z → k z = true := by
          rintro y z ⟨b,⟨c,_,e⟩,hbc⟩
          have hz := hbc.sublist.subset (show z ∈ [y,z] by simp)
          rw [← e] at hz
          exact (mem_filter.mp hz).2
        clear hx hy hl
        induction l generalizing x with
        | nil => contradiction
        | cons y l ih =>
          obtain ⟨hxy,hr⟩ := isChain_cons_cons.mp hw
          rcases mem_cons.mp ha with rfl|ha
          · exact haux' _ _ hxy
          exact ih y hr (mem_cons_of_mem _ ha) ha
    obtain ⟨r,hr,hrk,hrx,hry,hrs⟩ := expand hs hc h hw hl hk
    have hn : w ≠ [] := by intro e; rw [e,filter_nil] at hwk; exact p.nodes_ne_nil hwk.symm
    have eq := segment hs hc h hq hq' hn (hrx.trans (hx.trans hwx.symm))
      (hry.trans (hy.trans hwy.symm)) hr hrs
    rw [← hwk,eq,hrk]
  rintro rfl
  exact shrink (mapped h hq) (by rw [← hwk]; exact (filter_sublist).trans hq'.sublist)

end Shadow

theorem lemma_4_4 {T A : Set (Path U)} {S : I → Path V} {f : U → V}
    (hs : ∀ i, (S i).Simple) (hc : Consistent S) (h : ShadowSafe T S f)
    (ha : Subsystem T A) : ShadowSafe A S f := by
  induction ha with
  | refl => exact h
  | subset _ hsub ih =>
    exact Shadow.slice hs hc ih fun p hp => ⟨p,hsub hp,[],[],by simp⟩
  | @split B p q r _ hr he hj _ _ ih =>
    apply Shadow.slice hs hc ih
    rintro x (hx|hx|hx)
    · change x = p at hx
      subst x
      exact ⟨r,hr,[],q.nodes.tail,by rw [← hj,Path.join_nodes p q he,nil_append]⟩
    · change x = q at hx
      subst x
      exact ⟨r,hr,p.nodes.dropLast,[],by simp [← hj,Path.join_suffix]⟩
    exact ⟨x,hx.1,[],[],by simp⟩
  | delete v _ ih => exact Shadow.projected hs hc ih (· != v)

end UniqueShortestPaths
end
