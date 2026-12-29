import UniqueShortestPaths.Sides

/-! Theorem 1.4. Vertex deletion isolates the removed vertex in the common
ambient type. Each new arc lifts to a direct arc or a two-step walk. -/
noncomputable section
namespace UniqueShortestPaths.Path
open scoped Classical
variable {V : Type*} [Fintype V] {E : Set (Arc V)} {w : Vector V} {v a b : V}

def price (w : Vector V) (a b : V) := edge a b ⬝ᵥ w

def Route (E : Set (Arc V)) (w : Vector V) (v a b : V) (d : ℝ) :=
  (Allows E (a,b) ∧ d = price w a b) ∨
  (Allows E (a,v) ∧ Allows E (v,b) ∧ d = price w a v + price w v b)

def best (E : Set (Arc V)) (w : Vector V) (v a b : V) :=
  if Allows E (a,b) then
    if Allows E (a,v) ∧ Allows E (v,b) then min (price w a b) (price w a v + price w v b)
    else price w a b
  else price w a v + price w v b

def contract (E : Set (Arc V)) (w : Vector V) (v : V) : Set (Arc V) :=
  {e | e.val.1 ≠ v ∧ e.val.2 ≠ v ∧ ∃ d, Route E w v e.val.1 e.val.2 d}

def toll (E : Set (Arc V)) (w : Vector V) (v : V) : Vector V :=
  fun e => best E w v e.val.1 e.val.2

theorem cost_head (h : a ≠ b) :
    price (toll E w v) a b = best E w v a b := by
  simp [price,edge,h,toll,dotProduct,Pi.single_apply]

theorem cheap {d : ℝ} (ha : a ≠ v) (hb : b ≠ v) (hn : a ≠ b) (hr : Route E w v a b d) :
    Allows (contract E w v) (a,b) ∧ price (toll E w v) a b ≤ d := by
  refine ⟨⟨hn,ha,hb,d,hr⟩,?_⟩
  rw [cost_head hn]
  rcases hr with ⟨h,rfl⟩|⟨h,k,rfl⟩
  · simp only [best,ite_eq_left h]; split
    · exact min_le_left _ _
    · exact le_rfl
  simp only [best,ite_eq_left (And.intro h k)]
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem attain (h : Allows (contract E w v) (a,b)) :
    a ≠ v ∧ b ≠ v ∧ Route E w v a b (price (toll E w v) a b) := by
  obtain ⟨hn,ha,hb,d,hd⟩ := h
  refine ⟨ha,hb,?_⟩
  rw [cost_head hn]
  by_cases hp : Allows E (a,b)
  · by_cases hq : Allows E (a,v) ∧ Allows E (v,b)
    · simp only [best,ite_eq_left hp,ite_eq_left hq]
      rcases le_total (price w a b) (price w a v + price w v b) with hl|hl
      · exact .inl ⟨hp,min_eq_left hl⟩
      exact .inr ⟨hq.1,hq.2,min_eq_right hl⟩
    exact .inl ⟨hp,by simp [best,hp,hq]⟩
  have ht := hd.resolve_left (fun h => hp h.1)
  exact .inr ⟨ht.1,ht.2.1,by simp [best,hp]⟩

def omitNode (v : V) (p : Path V) := p.nodes.filter (· != v)

theorem lift_walk {q : Path V} (hq : q.Walk (contract E w v)) (hs : q.source ≠ v) :
    ∃ p : Path V, p.Walk E ∧ p.source = q.source ∧ p.target = q.target ∧
      omitNode v p = q.nodes ∧ p.cost w = q.cost (toll E w v) := by
  induction q with
  | last a =>
    change a ≠ v at hs
    exact ⟨last a,⟨trivial,by simp [flow]⟩,rfl,rfl,by simp [omitNode,nodes,hs],rfl⟩
  | step a q ih =>
    obtain ⟨ht,hq⟩ := (walk_step _ _ _).mp hq
    obtain ⟨ha,hb,hr⟩ := attain ht
    obtain ⟨r,hw,h1,h2,h3,h4⟩ := ih hq hb
    unfold Route price at hr
    unfold omitNode at h3
    rcases hr with ⟨h,he⟩|⟨h,k,he⟩
    · refine ⟨step a r,(walk_step _ _ _).mpr ⟨by rwa [h1],hw⟩,rfl,h2,?_,?_⟩
      · simp [omitNode,nodes,ha,h3]
      · simp only [cost,h1,h4,he]
    refine ⟨step a (step v r),(walk_step _ _ _).mpr
      ⟨h,(walk_step _ _ _).mpr ⟨by rwa [h1],hw⟩⟩,rfl,h2,?_,?_⟩
    · simp [omitNode,nodes,ha,h3]
    · simp only [cost,show (step v r).source = v from rfl,h1,h4,he,add_assoc]

theorem project_walk (p : Path V) (hp : p.Walk E) (hs : p.Simple)
    (ha : p.source ≠ v) (hb : p.target ≠ v) (w : Vector V) :
    ∃ q : Path V, q.Walk (contract E w v) ∧ q.source = p.source ∧ q.target = p.target ∧
      omitNode v p = q.nodes ∧ q.cost (toll E w v) ≤ p.cost w := by
  cases p with
  | last a =>
    change a ≠ v at ha
    exact ⟨last a,⟨trivial,by simp [flow]⟩,rfl,rfl,by simp [omitNode,nodes,ha],le_rfl⟩
  | step a p =>
    change a ≠ v at ha
    obtain ⟨h0,hp⟩ := (walk_step _ _ _).mp hp
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
    by_cases h : p.source = v
    · cases p with
      | last b => exact False.elim (hb h)
      | step b p =>
        change b = v at h
        subst b
        obtain ⟨h1,hp⟩ := (walk_step _ _ _).mp hp
        have hv : p.source ≠ v := Ne.symm h1.choose
        have hx : a ≠ p.source := fun e => hn (List.mem_cons.mpr (.inr (e.symm ▸ p.source_mem)))
        obtain ⟨he,hc⟩ := cheap (w := w) ha hv hx (.inr ⟨h0,h1,rfl⟩)
        obtain ⟨r,hw,rs,rt,rl,rc⟩ := project_walk p hp (List.nodup_cons.mp hs).2 hv hb w
        refine ⟨step a r,(walk_step _ _ _).mpr ⟨by rwa [rs],hw⟩,rfl,rt,?_,?_⟩
        · unfold omitNode at rl
          simp [omitNode,nodes,ha,rl]
        · simp only [cost,show (step v p).source = v from rfl,rs,← add_assoc]
          exact add_le_add hc rc
    have hx : a ≠ p.source := fun e => hn (e.symm ▸ p.source_mem)
    obtain ⟨he,hc⟩ := cheap (w := w) ha h hx (.inl ⟨h0,rfl⟩)
    obtain ⟨r,hw,rs,rt,rl,rc⟩ := project_walk p hp hs h hb w
    refine ⟨step a r,(walk_step _ _ _).mpr ⟨by rwa [rs],hw⟩,rfl,rt,?_,?_⟩
    · unfold omitNode at rl
      simp [omitNode,nodes,ha,rl]
    · simp only [cost,rs]
      exact add_le_add hc rc
termination_by p

theorem Optimal.delete (p : Path V) (hp : p.Optimal E w) (q : Path V)
    (he : omitNode v p = q.nodes) : q.Optimal (contract E w v) (toll E w v) := by
  by_cases hs : p.source = v
  · cases p with
    | last a => exact False.elim (q.nodes_ne_nil (by simpa [omitNode,nodes,show a = v from hs] using he.symm))
    | step a p =>
      change a = v at hs
      subst a
      exact Optimal.delete p hp.tail q (by simpa [omitNode,nodes] using he)
  by_cases ht : p.target = v
  · obtain ⟨r,hr⟩ : ∃ r, p = snoc v r := by
      have hr := p.reverse_reverse
      cases hx : p.reverse with
      | last b =>
        have h := congrArg source hx
        have k := congrArg target hx
        rw [source_reverse] at h
        rw [target_reverse] at k
        change p.target = b at h
        change p.source = b at k
        exact False.elim (hs (k.trans (h.symm.trans ht)))
      | step b r =>
        have h := congrArg source hx
        rw [source_reverse] at h
        change p.target = b at h
        rw [hx,Path.reverse,← h,ht] at hr
        exact ⟨r.reverse,hr.symm⟩
    subst p
    have ho : r.Optimal E w := hp.prefix ⟨[v],(nodes_snoc v r).symm⟩
    exact Optimal.delete r ho q (by simpa [omitNode] using he)
  obtain ⟨r,hw,rs,rt,rl,rc⟩ := project_walk p hp.1 hp.simple hs ht w
  obtain rfl := nodes_inj (rl.symm.trans he)
  refine ⟨hw,fun t h h1 h2 hn => ?_⟩
  obtain ⟨x,hx,xs,xt,xl,xc⟩ := lift_walk h (by rwa [h1,rs])
  have hne : x ≠ p := by
    rintro rfl
    exact hn (nodes_inj (xl.symm.trans rl))
  exact lt_of_le_of_lt rc ((hp.2 x hx (xs.trans (h1.trans rs)) (xt.trans (h2.trans rt)) hne).trans_eq xc)
termination_by p.nodes.length
decreasing_by
  · subst_vars; simp [nodes]
  · rw [hr]; simp

end UniqueShortestPaths.Path
