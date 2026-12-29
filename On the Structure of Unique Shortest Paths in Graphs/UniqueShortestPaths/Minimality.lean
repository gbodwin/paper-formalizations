import UniqueShortestPaths.Assembly

/-! A side of a word after deleting vertices remembers the entire
interval which it replaced. Runs are indexed by occurrences. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
open Finset
variable {V : Type*} {p q : Path V} {K : V → Bool} {n : ℕ} {y : V → Fin n}

theorem join_left (he : p.target = q.source) : (q.join p).source = p.source := by
  cases p with
  | last => exact he.symm
  | step => rfl

theorem join_right (p q : Path V) : (q.join p).target = q.target := by
  induction p with
  | last => rfl
  | step _ _ ih => exact ih

theorem join_edges (he : p.target = q.source) : (q.join p).sides = p.sides ++ q.sides := by
  induction p with
  | last => rfl
  | step a p ih =>
    change p.target = q.source at he
    rw [Path.join,Path.sides,join_left he,ih he,Path.sides,List.cons_append]

theorem total (y : V → Fin n) (p : Path V) :
    length y p = (p.sides.map (fun e => dist y e.1 e.2)).sum := by
  exact Path.sum_get p.sides (fun e => dist y e.1 e.2)

theorem join_total (y : V → Fin n) (he : p.target = q.source) :
    length y (q.join p) = length y p + length y q := by
  simp only [total,join_edges he,List.map_append,List.sum_append]

theorem edges_snoc (p : Path V) (a : V) :
    (p.snoc a).sides = p.sides ++ [(p.target,a)] := by
  induction p with
  | last => rfl
  | step x p ih => simp [Path.snoc,Path.sides,ih,Path.target]

theorem edges_rev (p : Path V) :
    p.reverse.sides = (p.sides.map Prod.swap).reverse := by
  induction p with
  | last => rfl
  | step x p ih => simp [Path.reverse,edges_snoc,ih,Path.sides]

theorem rev_total (y : V → Fin n) (p : Path V) :
    length y p.reverse = length y p := by
  rw [total,total,edges_rev,List.map_reverse,List.sum_reverse,List.map_map]
  congr 2
  funext e
  exact min_comm _ _

abbrev Runs (p : Path V) := Fin p.sides.length → Path V

def roll : (p : Path V) → Runs p → Path V
  | .last a, _ => .last a
  | .step _ p, f => (roll p (fun i => f i.succ)).join (f (0 : Fin (p.sides.length+1)))

structure Fits (K : V → Bool) (e : V × V) (p : Path V) : Prop where
  start : p.source = e.1
  finish : p.target = e.2
  keep : p.nodes.filter K = [e.1,e.2]

def Valid (K : V → Bool) (p : Path V) (f : Runs p) :=
  (∀ x ∈ p.nodes, K x = true) ∧ ∀ j, Fits K (p.sides.get j) (f j)

theorem kept {l r : List V} (h : l.filter K = r) : ∀ x ∈ r, K x = true :=
  fun _ hx => (List.mem_filter.mp (h.symm ▸ hx)).2

theorem filter_join {a : V} {l : List V}
    (he : p.target = q.source) (hp : p.nodes.filter K = [a,q.source])
    (hq : q.nodes.filter K = l) : (q.join p).nodes.filter K = a :: l := by
  have ht : p.nodes = p.nodes.dropLast ++ [q.source] := by
    rw [← he]
    exact (show p.nodes.dropLast ++ [p.target] = p.nodes from by
      have hx := List.dropLast_append_getLast p.nodes_ne_nil
      rwa [show p.nodes.getLast p.nodes_ne_nil = p.target from Option.some.inj
        ((List.getLast?_eq_getLast_of_ne_nil _).symm.trans (Shadow.ends p).2)] at hx).symm
  have hk := kept hp q.source (by simp)
  rw [ht,List.filter_append,show [q.source].filter K = [q.source] by simp [hk]] at hp
  have hh : p.nodes.dropLast.filter K = [a] := List.append_cancel_right hp
  rw [Path.join_suffix,List.filter_append,hh,hq]; rfl

variable {f : Runs p}

structure Rolled (K : V → Bool) (p : Path V) (f : Runs p) (y : V → Fin n) : Prop where
  start : (roll p f).source = p.source
  finish : (roll p f).target = p.target
  keep : (roll p f).nodes.filter K = p.nodes
  cost : length y (roll p f) = ∑ j, length y (f j)
  edges : ∀ e, e ∈ (roll p f).sides ↔ ∃ j, e ∈ (f j).sides

theorem spec (y : V → Fin n) (h : Valid K p f) : Rolled K p f y := by
  induction p with
  | last a =>
    have ha := h.1 a (by simp [Path.nodes])
    refine ⟨rfl,rfl,by simp [roll,Path.nodes,ha],?_,?_⟩
    · change length y (.last a) = ∑ j : Fin 0, length y (f j)
      simp [total,Path.sides]
    intro e; simp [roll,Path.sides]
  | step a p ih =>
    let g : Runs p := fun j => f j.succ
    have ih' := ih (f := g) ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx),fun j => h.2 j.succ⟩
    have hv : Fits K (a,p.source) (f (0 : Fin (p.sides.length+1))) := h.2 (0 : Fin (p.sides.length+1))
    have he : (f (0 : Fin (p.sides.length+1))).target = (roll p g).source := hv.finish.trans ih'.start.symm
    refine ⟨(join_left he).trans hv.start,(join_right _ _).trans ih'.finish,
      filter_join he (by rw [ih'.start]; exact hv.keep) ih'.keep,?_,?_⟩
    · change length y ((roll p g).join (f (0 : Fin (p.sides.length+1)))) = ∑ j : Fin (p.sides.length+1), length y (f j)
      rw [join_total y he,ih'.cost,Fin.sum_univ_succ]
    intro e
    change e ∈ ((roll p g).join (f (0 : Fin (p.sides.length+1)))).sides ↔ ∃ j : Fin (p.sides.length+1), e ∈ (f j).sides
    rw [join_edges he,List.mem_append,ih'.edges]
    exact ⟨fun h => h.elim (fun h => ⟨(0 : Fin (p.sides.length+1)),h⟩) (fun ⟨j,hj⟩ => ⟨j.succ,hj⟩),
      fun ⟨j,hj⟩ => Fin.cases (motive := fun i => e ∈ (f i).sides →
        e ∈ (f (0 : Fin (p.sides.length+1))).sides ∨ ∃ l, e ∈ (g l).sides)
          Or.inl (fun i h => Or.inr ⟨i,h⟩) j hj⟩

theorem head_tail (p : Path V) : p.nodes = p.source :: p.nodes.tail := by cases p <;> rfl

theorem split_runs (hs : p.Simple) (hf : p.nodes.filter K = q.nodes)
    (ha : p.source = q.source) (hb : p.target = q.target) :
    ∃ f : Runs q, Valid K q f ∧ roll q f = p := by
  induction q generalizing p with
  | last a =>
    have h : p = .last a := (Path.same_singleton hs (ha.trans hb.symm)).trans
      (congrArg Path.last ha)
    subst p
    exact ⟨fun j => Fin.elim0 j,⟨kept hf,fun j => Fin.elim0 j⟩,rfl⟩
  | step a q ih =>
    change p.source = a at ha
    change p.target = q.target at hb
    have hk := kept hf
    have hka : K a = true := hk a List.mem_cons_self
    have hkb : K q.source = true := hk q.source (List.mem_cons_of_mem _ q.source_mem)
    have htail : p.nodes.tail.filter K = q.source :: q.nodes.tail := by
      rw [head_tail p,ha,Path.nodes,List.filter_cons_of_pos hka,head_tail q] at hf
      exact (List.cons.inj hf).2
    obtain ⟨s,t,he,hs',_,ht⟩ := List.filter_eq_cons_iff.mp htail
    have hnull : s.filter K = [] := List.filter_eq_nil_iff.mpr hs'
    let r := Path.ending q.source (a :: s)
    obtain ⟨z,hz⟩ := Shadow.asPath (List.cons_ne_nil q.source t)
    have hz' : z.source = q.source := by
      have := (Shadow.ends z).1
      rw [← hz] at this
      exact Option.some.inj this.symm
    have hp : p.nodes = (a :: s) ++ z.nodes := by
      rw [head_tail p,ha,he,← hz]; rfl
    have hjoin : p = z.join r := by
      apply Path.nodes_inj
      rw [hp,Path.join_suffix,(Path.ending_spec _ _).1,List.dropLast_concat]
    have hzs : z.Simple := (List.nodup_append.mp (show ((a :: s) ++ z.nodes).Nodup from
      hp ▸ (show p.nodes.Nodup from hs))).2.1
    have hf' : z.nodes.filter K = q.nodes := by
      rw [← hz,List.filter_cons_of_pos hkb,ht,← head_tail]
    obtain ⟨f,hv,hr⟩ := ih hzs hf' hz' (by rw [hjoin,join_right] at hb; exact hb)
    let g : Runs (.step a q) := Fin.cons (α := fun _ : Fin (q.sides.length+1) => Path V) r f
    refine ⟨g,⟨hk,?_⟩,?_⟩
    · intro j
      change Fin (q.sides.length+1) at j
      cases j using Fin.cases with
      | zero =>
        change Fits K (a,q.source) (Fin.cons (α := fun _ : Fin (q.sides.length+1) => Path V) r f 0)
        rw [Fin.cons_zero]
        refine ⟨rfl,(Path.ending_spec _ _).2,?_⟩
        rw [(Path.ending_spec _ _).1,List.filter_append,List.filter_cons_of_pos hka,hnull]
        simp [hkb]
      | succ j =>
        change Fits K (q.sides.get j) (Fin.cons (α := fun _ : Fin (q.sides.length+1) => Path V) r f j.succ)
        rw [Fin.cons_succ]
        exact hv.2 j
    change (roll q (fun i => Fin.cons (α := fun _ : Fin (q.sides.length+1) => Path V) r f i.succ)).join (Fin.cons (α := fun _ : Fin (q.sides.length+1) => Path V) r f 0) = p
    simp only [Fin.cons_succ,Fin.cons_zero,hr,hjoin]

end UniqueShortestPaths.Twist
end

/-! Only complete prescribed words can have a distinct rival of
equal cost. Reversal is allowed independently for every word. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
variable {V I : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {p q : Path V}

def read (d : Bool) (p : Path V) := if d then p.reverse else p

theorem read_edge {d : Bool} {e : V × V} (h : e ∈ (read d p).sides) :
    ∃ z ∈ p.sides, Unordered e z := by
  cases d with
  | false => exact ⟨_,h,.inl rfl⟩
  | true =>
    change e ∈ p.reverse.sides at h
    rw [edges_rev,List.mem_reverse,List.mem_map] at h
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z,hz,.inr rfl⟩

theorem read_flip (d : Bool) (p : Path V) : read (!d) p = (read d p).reverse := by
  cases d <;> simp [read]

theorem read_mem (d : Bool) {e : V × V} (h : e ∈ p.sides) :
    ∃ z ∈ (read d p).sides, Unordered z e := by
  cases d with
  | false => exact ⟨_,h,.inl rfl⟩
  | true => exact ⟨e.swap,by simp [read,edges_rev,h],.inr rfl⟩

theorem chain {e f g : V × V} (h : Unordered e f) (k : Unordered f g) :
    Unordered e g := by
  rcases h with rfl|rfl
  · exact k
  rcases k with rfl|rfl
  · exact .inr rfl
  exact .inl rfl

theorem via_read (C : I → Path V) (i : I) (d : Bool) : Via C (read d (C i)) := by
  intro e he
  obtain ⟨z,hz,hu⟩ := read_edge he
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
  exact ⟨⟨i,j⟩,hu⟩

theorem via_rev (h : Via C p) : Via C p.reverse := by
  intro e he
  obtain ⟨z,hz,hu⟩ := read_edge (d := true) (p := p) he
  obtain ⟨s,hs⟩ := h z hz
  exact ⟨s,chain hu hs⟩

theorem identified (h : Isolated b y) {i j : I} {d u : Bool} {e f : V × V}
    (he : e ∈ (read d (C i)).sides) (hf : f ∈ (read u (G j)).sides)
    (huf : Unordered e f) :
    ∃ s : Side C, s.1 = i ∧ (b.matchSide s).1 = j ∧ Unordered e (label C s) := by
  obtain ⟨z,hz,hu⟩ := read_edge he
  obtain ⟨r,hr,hv⟩ := read_edge hf
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hz
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
  let s : Side C := ⟨i,l⟩
  let t : Side G := ⟨j,k⟩
  have hh : s = b.matchSide.symm t :=
    h.unique _ _ (by rw [b.same (b.matchSide.symm t),Equiv.apply_symm_apply]; exact chain (UPairing.sym hu) (chain huf hv))
  exact ⟨s,rfl,by rw [hh,Equiv.apply_symm_apply],hu⟩

theorem disjoint (h : Isolated b y) {i : I} {d : Bool} {e : V × V}
    (he : e ∈ (read d (C i)).sides) (hf : e ∈ (read d (G i)).sides) : False := by
  obtain ⟨s,hs,ht,_⟩ := identified h he hf (.inl rfl)
  exact h.apart s (hs.trans ht.symm)

theorem only_read (h : Isolated b y) {i : I} {d : Bool} (hv : Via C p)
    (ha : (read d (C i)).source = p.source) (hb : (read d (C i)).target = p.target)
    (hl : length y p ≤ length y (read d (C i))) :
    p = read d (C i) ∨ p = read d (G i) := by
  cases d with
  | false => exact h.only i p hv ha hb hl
  | true =>
    simp only [read,ite_true,Path.source_reverse,Path.target_reverse,rev_total] at ha hb hl ⊢
    have := h.only i _ (via_rev hv) (by simpa using hb) (by simpa using ha) (by simpa [rev_total] using hl)
    rcases this with e|e
    · left; rw [← e,Path.reverse_reverse]
    right; rw [← e,Path.reverse_reverse]

theorem parts (hs : p.nodes <:+: q.nodes) :
    ∃ l r : Path V, l.target = p.source ∧ p.target = r.source ∧ r.join (p.join l) = q := by
  obtain ⟨a,c,h⟩ := hs
  let l := Path.ending p.source a
  obtain ⟨r,hr⟩ := Shadow.asPath (List.cons_ne_nil p.target c)
  have he : p.target = r.source := by
    have := (Shadow.ends r).1
    rw [← hr] at this
    exact Option.some.inj this
  refine ⟨l,r,(Path.ending_spec _ _).2,he,?_⟩
  apply Path.nodes_inj
  rw [Path.join_nodes _ _ ((join_right l p).trans he),Path.join_suffix,
    (Path.ending_spec _ _).1,List.dropLast_concat,← hr]
  exact h

theorem via_interval (h : Via C q) (hs : p.nodes <:+: q.nodes) :
    ∀ e ∈ p.sides, ∃ s : Side C, Unordered e (label C s) := by
  obtain ⟨l,r,ha,hb,rfl⟩ := parts hs
  intro e he
  exact h _ (by rw [join_edges ((join_right _ _).trans hb),join_edges ha]
                simp [he])

theorem interval_only (h : Isolated b y) {i : I} {d : Bool}
    (hs : p.nodes <:+: (read d (C i)).nodes) (hv : Via C q)
    (ha : p.source = q.source) (hb : p.target = q.target) (hne : q ≠ p)
    (hl : length y q ≤ length y p) : p = read d (C i) ∧ q = read d (G i) := by
  obtain ⟨l,r,hlp,hpr,hc⟩ := parts hs
  have hlq := hlp.trans ha
  have hqr := hb.symm.trans hpr
  let t := r.join (q.join l)
  have h1 := (join_right l p).trans hpr
  have h2 := (join_right l q).trans hqr
  have ht : Via C t := by
    intro e he
    unfold t at he
    rw [join_edges h2,join_edges hlq,
      List.mem_append,List.mem_append] at he
    rcases he with (he|he)|he
    · apply via_read C i d e
      rw [← hc,join_edges h1,join_edges hlp]; simp [he]
    · exact hv _ he
    apply via_read C i d e
    rw [← hc,join_edges h1]; simp [he]
  have halt := only_read (i := i) (d := d) h ht
    (by rw [← hc,join_left h1,join_left hlp]; exact ((join_left h2).trans (join_left hlq)).symm)
    (by rw [← hc,join_right]; exact (join_right _ _).symm)
    (by unfold t; rw [← hc,join_total y h2,join_total y h1,join_total y hlq,join_total y hlp]; omega)
  rcases halt with he|he
  · have hh := congrArg Path.nodes (he.trans hc.symm)
    unfold t at hh
    rw [Path.join_nodes _ _ h2,Path.join_nodes _ _ h1,Path.join_suffix,Path.join_suffix] at hh
    exact (hne (Path.nodes_inj (List.append_cancel_left (List.append_cancel_right hh)))).elim
  have hx : l.sides = [] ∧ r.sides = [] := by
    have aux (e) (he' : e ∈ l.sides ∨ e ∈ r.sides) : False := by
      apply disjoint (i := i) (d := d) (e := e) h
      · rw [← hc,join_edges h1,join_edges hlp]; simp only [List.mem_append]; tauto
      rw [← he]; unfold t; rw [join_edges h2,join_edges hlq]; simp only [List.mem_append]; tauto
    exact ⟨List.eq_nil_iff_forall_not_mem.mpr fun e h => aux e (.inl h),
      List.eq_nil_iff_forall_not_mem.mpr fun e h => aux e (.inr h)⟩
  have end_id {x : Path V} (he : x.target = r.source) : r.join x = x := by
    apply Path.nodes_inj
    rw [Path.join_nodes _ _ he]
    cases r with
    | last => simp [Path.nodes]
    | step => simp [Path.sides] at hx
  rw [end_id h1] at hc
  unfold t at he
  rw [end_id h2] at he
  cases l with
  | last => exact ⟨hc,he⟩
  | step => simp [Path.sides] at hx

end UniqueShortestPaths.Twist
end

/-! A shortcut would force two consecutive sides of one colorful
word to be matched to the same gray word. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
open Finset
variable {V I : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {p q : Path V} {K : V → Bool}

def direct (d : Bool) (e : V × V) := if d then e.swap else e

theorem directed_edge {d : Bool} {e : V × V} (h : e ∈ (read d p).sides) :
    direct d e ∈ p.sides := by
  cases d with
  | false => exact h
  | true =>
    change e ∈ p.reverse.sides at h
    rw [edges_rev,List.mem_reverse,List.mem_map] at h
    obtain ⟨z,hz,rfl⟩ := h
    exact hz

theorem fixed (d : Bool) (e : V × V) : Unordered (direct d e) e := by
  cases d
  · exact .inl rfl
  exact .inr rfl

theorem owner (h : Isolated b y) {i j : I} {d u : Bool} {e : V × V}
    (he : e ∈ (read d (C i)).sides) (hf : e ∈ (read u (G j)).sides) :
    ∃ s : Side C, s.1 = i ∧ (b.matchSide s).1 = j ∧ label C s = direct d e := by
  obtain ⟨s,ha,hb,hc⟩ := identified h he hf (.inl rfl)
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (directed_edge he)
  have ht : label C ⟨i,k⟩ = direct d e := hk
  have eq : s = ⟨i,k⟩ := h.unique _ _ (by rw [ht]; exact chain (UPairing.sym hc) (UPairing.sym (fixed d e)))
  exact ⟨s,ha,hb,by rw [eq]; exact ht⟩

theorem no_shortcut (h : Isolated b y) (hs : ∀ i, (C i).Simple)
    {i j : I} {d u : Bool} {e : V × V}
    (hp : Fits K e p)
    (hc : ∀ z ∈ p.sides, z ∈ (read d (C i)).sides)
    (hg : ∀ z ∈ p.sides, z ∈ (read u (G j)).sides) :
    ∀ x ∈ p.nodes, K x = true := by
  cases p with
  | last a =>
    intro x hx
    have he := hp.start
    change a = e.1 at he
    have hx' : x = a := by simpa [Path.nodes,Path.source] using hx
    exact kept hp.keep x (by simp [hx',he])
  | step a p =>
    cases p with
    | last z =>
      intro x hx
      have ha : a = e.1 := hp.start
      have hz : z = e.2 := hp.finish
      exact kept hp.keep x (by simpa [Path.nodes,ha,hz] using hx)
    | step a' p =>
      have hr : (a,a') ∈ (Path.step a (.step a' p)).sides := List.mem_cons_self
      have ht : (a',p.source) ∈ (Path.step a (.step a' p)).sides :=
        List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨s,ha,hb,he⟩ := owner h (hc _ hr) (hg _ hr)
      obtain ⟨r,ha',hb',he'⟩ := owner h (hc _ ht) (hg _ ht)
      have eq := h.positions s r (ha.trans ha'.symm) (hb.trans hb'.symm)
      rw [eq,he'] at he
      have hx : a = a' := by
        cases d <;> simp [direct] at he <;> first | exact he.1.symm | exact he.2.symm
      have hs' : (read d (C i)).Simple := by cases d <;> simp [read,hs]
      exact False.elim (Path.proper_side (Path.simple_proper hs') _ (hc _ hr) hx)

theorem kept_roll {f : Runs p} (h : Valid K p f) (hy : Rolled K p f y)
    (hk : ∀ j x, x ∈ (f j).nodes → K x = true) : roll p f = p := by
  have ha : ∀ x ∈ (roll p f).nodes, K x = true := by
    have aux (r : Path V) (hx : K r.source = true)
        (hh : ∀ e ∈ r.sides, K e.2 = true) : ∀ x ∈ r.nodes, K x = true := by
      induction r with
      | last a => simpa [Path.nodes,Path.source] using hx
      | step a r ih =>
        intro x hmem
        rcases List.mem_cons.mp hmem with rfl|hr
        · exact hx
        exact ih (hh _ List.mem_cons_self) (fun _ he => hh _ (List.mem_cons_of_mem _ he)) x hr
    apply aux _ (hy.start.symm ▸ h.1 _ p.source_mem)
    intro e he
    obtain ⟨j,hj⟩ := (hy.edges e).mp he
    apply hk j
    have ends (r : Path V) (he : e ∈ r.sides) : e.2 ∈ r.nodes := by
      induction r with
      | last => simp [Path.sides] at he
      | step a r ih =>
        rcases List.mem_cons.mp he with rfl|hr
        · exact List.mem_cons_of_mem _ r.source_mem
        exact List.mem_cons_of_mem _ (ih hr)
    exact ends _ hj
  exact Path.nodes_inj ((List.filter_eq_self.mpr ha).symm.trans hy.keep)

end UniqueShortestPaths.Twist
end

/-! Build the expanded competing words position by position using
the integral flow certificate, without identifying parallel sides. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
open Finset
variable {V I J : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {p q : Path V} {K : V → Bool} {P Q : J → Path V}

def reroute (m : Pairing P Q) (f : ∀ j, Runs (P j)) (j : J) : Runs (Q j) :=
  fun k => let s := m.matchSide.symm ⟨j,k⟩; f s.1 s.2

theorem reroute_valid (m : Pairing P Q) {f : ∀ j, Runs (P j)}
    (hf : ∀ j, Valid K (P j) (f j)) (j : J) :
    Valid K (Q j) (reroute m f j) := by
  have aux (k : Fin (Q j).sides.length) : Fits K ((Q j).sides.get k) (reroute m f j k) := by
    let s := m.matchSide.symm ⟨j,k⟩
    have he : (Q j).sides.get k = label P s := by rw [m.same]; unfold s; rw [Equiv.apply_symm_apply]; rfl
    rw [he]
    exact (hf s.1).2 s.2
  refine ⟨?_,aux⟩
  have hx : K (Q j).source = true := by rw [← m.start]; exact (hf j).1 _ (P j).source_mem
  have hh : ∀ e ∈ (Q j).sides, K e.2 = true := by
    intro e he
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp he
    exact kept (aux k).keep _ (by simp)
  clear aux
  generalize Q j = r at hx hh ⊢
  induction r with
  | last a => simpa [Path.nodes,Path.source] using hx
  | step a r ih =>
    intro x hmem
    rcases List.mem_cons.mp hmem with rfl|hr
    · exact hx
    exact ih (hh _ List.mem_cons_self) (fun _ he => hh _ (List.mem_cons_of_mem _ he)) x hr

theorem balance_runs [Fintype J] (m : Pairing P Q) {f : ∀ j, Runs (P j)}
    (hf : ∀ j, Valid K (P j) (f j)) (y : V → Fin n) :
    ∑ j, length y (roll (P j) (f j)) = ∑ j, length y (roll (Q j) (reroute m f j)) := by
  simp only [fun j => (spec y (hf j)).cost,fun j => (spec y (reroute_valid m hf j)).cost]
  let g (s : Side P) := length y (f s.1 s.2)
  exact (Fintype.sum_sigma g).symm.trans
    ((Equiv.sum_comp m.matchSide.symm g).symm.trans (Fintype.sum_sigma (g ∘ m.matchSide.symm)))

theorem transfer_runs (m : Pairing P Q) {f : ∀ j, Runs (P j)}
    (hf : ∀ j, Valid K (P j) (f j)) (y : V → Fin n) (z : V × V) :
    (∃ j, z ∈ (roll (P j) (f j)).sides) ↔
      ∃ j, z ∈ (roll (Q j) (reroute m f j)).sides := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨k,hk⟩ := ((spec y (hf j)).edges z).mp hj
    let s := m.matchSide ⟨j,k⟩
    refine ⟨s.1,((spec y (reroute_valid m hf s.1)).edges z).mpr ⟨s.2,?_⟩⟩
    let run (d : Side P) := f d.1 d.2
    change z ∈ (run (m.matchSide.symm (m.matchSide ⟨j,k⟩))).sides
    rw [Equiv.symm_apply_apply]; exact hk
  rintro ⟨j,hj⟩
  obtain ⟨k,hk⟩ := ((spec y (reroute_valid m hf j)).edges z).mp hj
  let s := m.matchSide.symm ⟨j,k⟩
  exact ⟨s.1,((spec y (hf s.1)).edges z).mpr ⟨s.2,hk⟩⟩

theorem complete_runs [Fintype J] (h : Isolated b y)
    (m : Pairing P Q) (hd : ∀ j, Q j ≠ P j) {f : ∀ j, Runs (P j)}
    (hf : ∀ j, Valid K (P j) (f j)) {a : J → I} {d : J → Bool}
    (hp : ∀ j, (roll (P j) (f j)).nodes <:+: (read (d j) (C (a j))).nodes) :
    ∀ j, roll (P j) (f j) = read (d j) (C (a j)) ∧
         roll (Q j) (reroute m f j) = read (d j) (G (a j)) := by
  let R j := roll (P j) (f j)
  let T j := roll (Q j) (reroute m f j)
  have aux (j) (hl : length y (T j) ≤ length y (R j)) :
      R j = read (d j) (C (a j)) ∧ T j = read (d j) (G (a j)) := by
    have h1 := spec y (hf j)
    have h2 := spec y (reroute_valid m hf j)
    apply interval_only h (hp j) _ (h1.start.trans ((m.start j).trans h2.start.symm))
      (h1.finish.trans ((m.finish j).trans h2.finish.symm)) _ hl
    · intro e he
      obtain ⟨k,hk⟩ := (transfer_runs m hf y e).mpr ⟨j,he⟩
      exact via_interval (via_read C (a k) (d k)) (hp k) e hk
    intro eq
    apply hd j
    exact Path.nodes_inj (h2.keep.symm.trans ((congrArg (fun r : Path V => r.nodes.filter K) eq).trans h1.keep))
  have le (j) : length y (R j) ≤ length y (T j) := by
    by_contra! lt
    obtain ⟨hh,ht⟩ := aux j lt.le
    rw [hh,ht] at lt
    cases h' : d j <;> simp [read,h',rev_total,h.equal] at lt
  intro j
  apply aux j
  by_contra! lt
  have hl : ∑ k, length y (R k) < ∑ k, length y (T k) :=
    sum_lt_sum (fun k _ => le k) ⟨j,mem_univ j,lt⟩
  exact (balance_runs m hf y).not_lt hl

end UniqueShortestPaths.Twist
end

/-! Every parent participates. Connectedness is needed only for this step. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
open Finset Set
variable {V I J : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {p q : Path V} {K : V → Bool} {P Q : J → Path V}

theorem faithful (h : Isolated b y) {a : J → I} {d : J → Bool}
    (he : ∀ z, (∃ j, z ∈ (read (d j) (C (a j))).sides) ↔
      ∃ j, z ∈ (read (d j) (G (a j))).sides) : b.Closed (range a) := by
  intro s
  constructor
  · rintro ⟨j,hj⟩
    have hh : label C s ∈ (C (a j)).sides := by rw [hj]; exact List.get_mem _ _
    obtain ⟨z,hz,hu⟩ := read_mem (d j) hh
    obtain ⟨k,hk⟩ := (he z).mp ⟨j,hz⟩
    obtain ⟨t,_,ht,hw⟩ := identified h hz hk (.inl rfl)
    obtain rfl := h.unique t s (chain (UPairing.sym hw) hu)
    exact ⟨k,ht.symm⟩
  rintro ⟨j,hj⟩
  have hh : label C s ∈ (G (a j)).sides := by rw [hj,b.same]; exact List.get_mem _ _
  obtain ⟨z,hz,hu⟩ := read_mem (d j) hh
  obtain ⟨k,hk⟩ := (he z).mpr ⟨j,hz⟩
  obtain ⟨t,ht,_,hw⟩ := identified h hk hz (.inl rfl)
  obtain rfl := h.unique t s (chain (UPairing.sym hw) hu)
  exact ⟨k,ht.symm⟩

theorem recover [Fintype J] [Nonempty J] (h : Isolated b y) (hc : b.Connected)
    (hs : ∀ i, (C i).Simple)
    (m : Pairing P Q) (hd : ∀ j, Q j ≠ P j) {f : ∀ j, Runs (P j)}
    (hf : ∀ j, Valid K (P j) (f j)) {a : J → I} {d : J → Bool}
    (hp : ∀ j, (roll (P j) (f j)).nodes <:+: (read (d j) (C (a j))).nodes) :
    ∀ i, ∃ j, P j = read (d j) (C i) := by
  have both := complete_runs h m hd hf hp
  have closed : b.Closed (range a) := by
    apply faithful (d := d) h
    intro z
    simpa only [fun j => (both j).1,fun j => (both j).2] using transfer_runs m hf y z
  intro i
  obtain ⟨j,rfl⟩ := hc _ closed (Set.range_nonempty _) i
  refine ⟨j,Eq.trans ?_ (both j).1⟩
  symm
  apply kept_roll (hf j) (spec y (hf j))
  intro k
  let s : Side P := ⟨j,k⟩
  let t := m.matchSide s
  apply no_shortcut (i := a j) (j := a t.1) (d := d j) (u := d t.1) h hs ((hf j).2 k)
  · intro e he
    rw [← (both j).1]
    exact ((spec y (hf j)).edges e).mpr ⟨k,he⟩
  intro e he
  rw [← (both t.1).2]
  refine ((spec y (reroute_valid m hf t.1)).edges e).mpr ⟨t.2,?_⟩
  let run (d : Side P) := f d.1 d.2
  change e ∈ (run (m.matchSide.symm (m.matchSide s))).sides
  rw [Equiv.symm_apply_apply]; exact he

end UniqueShortestPaths.Twist
end

/-! A nonstrong family obtained by trimming and deletion must
retain all the original prescribed words up to reversal. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
open Set
variable {V I : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {p q : Path V} {K : V → Bool} {T : Set (Path V)}

def Clip (C : I → Path V) (K : V → Bool) (p : Path V) :=
  ∃ (i : I) (d : Bool) (r : Path V), r.nodes <:+: (read d (C i)).nodes ∧ r.nodes.filter K = p.nodes

theorem flip_clip (hp : Clip C K p) : Clip C K p.reverse := by
  obtain ⟨i,d,r,⟨a,z,he⟩,hk⟩ := hp
  refine ⟨i,!d,r.reverse,⟨z.reverse,a.reverse,?_⟩,?_⟩
  · simp [read_flip,← he,List.append_assoc]
  simp [hk]

theorem clip_simple (hs : ∀ i, (C i).Simple) (hp : Clip C K p) : p.Simple := by
  obtain ⟨i,d,r,hr,hk⟩ := hp
  have hi : (read d (C i)).Simple := by cases d <;> simp [read,hs]
  unfold Path.Simple
  rw [← hk]
  exact (hr.sublist.nodup hi).filter _

theorem clip_runs (hs : ∀ i, (C i).Simple) (hp : Clip C K p) :
    ∃ (i : I) (d : Bool) (f : Runs p), Valid K p f ∧
      (roll p f).nodes <:+: (read d (C i)).nodes := by
  obtain ⟨i,d,r,hr,hk⟩ := hp
  obtain ⟨a,x,z,hx,hf,ha,hb,_⟩ := Shadow.trim hk p.nodes_ne_nil
  have hn : x ≠ [] := by intro he; rw [he,List.filter_nil] at hf; exact p.nodes_ne_nil hf.symm
  obtain ⟨u,rfl⟩ := Shadow.asPath hn
  have ht : u.nodes <:+: (read d (C i)).nodes :=
    List.IsInfix.trans (show u.nodes <:+: r.nodes from ⟨a,z,hx.symm⟩) hr
  have hi : (read d (C i)).Simple := by cases d <;> simp [read,hs]
  rw [(Shadow.ends u).1,(Shadow.ends p).1] at ha
  rw [(Shadow.ends u).2,(Shadow.ends p).2] at hb
  obtain ⟨f,hv,he⟩ := split_runs (p := u) (ht.sublist.nodup hi) hf (Option.some.inj ha) (Option.some.inj hb)
  exact ⟨i,d,f,hv,he.symm ▸ ht⟩

theorem covers [Fintype V] (h : Isolated b y) (hc : b.Connected) (hs : ∀ i, (C i).Simple)
    (ht : T.Finite) (hp : ∀ p ∈ T, Clip C K p)
    (hn : ¬ SetStrong (saturate T)) : ∀ i, C i ∈ saturate T := by
  let : Fintype T := ht.fintype
  let R : T → Path V := Subtype.val
  have hr : range R = T := Subtype.range_coe
  have hR : range (both R) = saturate T := by rw [← saturate_range,hr]
  have aux (p) (hm : p ∈ saturate T) : Clip C K p := by
    rcases hm with hm|hm
    · exact hp _ hm
    simpa using flip_clip (hp _ hm)
  rw [← hR,strong_range] at hn
  have hclip (j) : Clip C K (both R j) := aux _ (hR ▸ mem_range_self j)
  obtain ⟨w,k,Q,hne,hd,he⟩ := paired_faces (fun j => clip_simple hs (hclip j)) hn
  let P := both R ∘ k
  have hh (j) : P j ∈ saturate T := hR ▸ mem_range_self (k j)
  obtain ⟨m,hm⟩ := match_occurrences (P := P) (Q := Q)
    (fun j => Path.simple_proper (clip_simple hs (hclip (k j)))) (fun j => (hd j).proper) he
  let c : Pairing P Q := ⟨fun j => (hd j).start.symm,fun j => (hd j).finish.symm,m,hm⟩
  choose a d f hf hx using fun j => clip_runs hs (aux _ (hh j))
  intro i
  obtain ⟨j,hj⟩ := recover h hc hs c (fun j => (hd j).different) hf hx i
  have hu := hh j
  rw [hj] at hu
  cases e : d j <;> simp [read,e] at hu <;> exact hu

end UniqueShortestPaths.Twist
end

/-! On a first proper step we get strong metrizability. Further steps
inherit it by the subsystem theorems. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical
open Set
variable {V I : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {p q r : Path V} {T A : Set (Path V)}

structure Full (b : Pairing C G) (y : V → Fin n) : Prop extends Isolated b y where
  connected : b.Connected
  simple : ∀ i, (C i).Simple
  long : ∀ i, 3 ≤ (C i).nodes.length
  used : ∀ x, ∃ i, x ∈ (C i).nodes

namespace Full

theorem no_reverse (h : Full b y) (i : I) : (C i).reverse ∉ range C := by
  rintro ⟨j,hj⟩
  have he : (C i).sides ≠ [] := by
    intro e
    have hx := Path.nodes_count (C i)
    rw [e,List.length_nil] at hx
    have := h.long i
    omega
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ he
  have he' : e.swap ∈ (C j).sides := by rw [hj,edges_rev,List.mem_reverse]; exact List.mem_map_of_mem he
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp he
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp he'
  have hi : j = i := congrArg Sigma.fst (h.unique ⟨j,l⟩ ⟨i,k⟩ (.inr (hl.trans (congrArg Prod.swap hk.symm))))
  subst j
  have hh : (C i).source = (C i).target := by simpa using congrArg Path.source hj
  have hm := h.long i
  rw [Shadow.one (h.simple i) hh,List.length_singleton] at hm
  omega

theorem reading (hr : r ∈ saturate (range C)) : ∃ i d, r = read d (C i) := by
  rcases hr with ⟨i,rfl⟩|⟨i,he⟩
  · exact ⟨i,false,rfl⟩
  exact ⟨i,true,by simp [read,he]⟩

theorem whole (hr : r ∈ saturate (range C)) (hx : p.nodes <:+: r.nodes) :
    Clip C (fun _ => true) p := by
  obtain ⟨i,d,rfl⟩ := reading hr
  exact ⟨i,d,p,hx,by simp⟩

theorem sub_sat (h : A ⊆ saturate T) : saturate A ⊆ saturate T := by
  rintro p (hp|hp)
  · exact h hp
  exact (saturate_reverse _ _).mp (h hp)

variable [Fintype I] [Fintype V]

theorem select (h : Full b y) (ht : T ⊆ saturate (range C))
    (hn : ¬ SetStrong (saturate T)) : saturate T = saturate (range C) := by
  have hf : (saturate (range C)).Finite := by rw [saturate_range]; exact finite_range _
  have hx := covers h.toIsolated h.connected h.simple (hf.subset ht)
    (fun p hp => whole (ht hp) (List.infix_refl _)) hn
  exact Set.Subset.antisymm (sub_sat ht) (sub_sat (by rintro _ ⟨i,rfl⟩; exact hx i))

theorem lower (h : Full b y) (hr : r ∈ saturate (range C))
    (he : p.target = q.source) (hj : q.join p = r)
    (hp : 1 < p.nodes.length) (hq : 1 < q.nodes.length)
    (ht : T ⊆ insert p (insert q (saturate (range C) \ {r,r.reverse}))) :
    SetStrong (saturate T) := by
  have hf : (saturate (range C)).Finite := by rw [saturate_range]; exact finite_range _
  have hf' := (((hf.subset (show saturate (range C) \ {r,r.reverse} ⊆ saturate (range C)
    from Set.sdiff_subset)).insert q).insert p).subset ht
  have hx : ∀ x ∈ T, Clip C (fun _ => true) x := by
    intro x hx
    rcases ht hx with h|h|h
    · change x = p at h
      subst x
      exact whole hr ⟨[],q.nodes.tail,by simp [← hj,Path.join_nodes _ _ he]⟩
    · change x = q at h
      subst x
      exact whole hr ⟨p.nodes.dropLast,[],by simp [← hj,Path.join_suffix]⟩
    exact whole h.1 (List.infix_refl _)
  by_contra hn
  have hu := covers h.toIsolated h.connected h.simple hf' hx hn
  have hs : saturate (range C) ⊆ saturate T := sub_sat (by rintro _ ⟨i,rfl⟩; exact hu i)
  have hl : r.nodes.length + 1 = p.nodes.length + q.nodes.length := by
    rw [← hj,Path.join_nodes p q he,List.length_append,List.length_tail]; omega
  have aux (x) (hm : x ∈ T) (hy : x = r ∨ x = r.reverse) : False := by
    have hl' : x.nodes.length = r.nodes.length := by rcases hy with rfl|rfl <;> simp
    rcases ht hm with hh|hh|hh
    · change x = p at hh; subst x; omega
    · change x = q at hh; subst x; omega
    exact hh.2 hy
  rcases hs hr with hv|hv
  · exact aux r hv (.inl rfl)
  exact aux r.reverse hv (.inr rfl)

theorem remove (h : Full b y) (ht : T ⊆ saturate (range C)) (v : V) :
    SetStrong (saturate {q | ∃ p ∈ T, Path.omitNode v p = q.nodes}) := by
  let A := {q : Path V | ∃ p ∈ T, Path.omitNode v p = q.nodes}
  have hf : (saturate (range C)).Finite := by rw [saturate_range]; exact finite_range _
  have hf' : A.Finite := (Minimal.descend (hf.subset ht) (.delete v .refl)).1
  have hx : ∀ q ∈ A, Clip C (fun x => x != v) q := by
    rintro q ⟨p,hp,he⟩
    obtain ⟨i,d,hh⟩ := reading (ht hp)
    exact ⟨i,d,p,hh ▸ List.infix_refl _,he⟩
  by_contra hn
  have hu := covers h.toIsolated h.connected h.simple hf' hx hn
  obtain ⟨i,hi⟩ := h.used v
  have aux (q) (hq : q ∈ A) (hv : v ∈ q.nodes) : False := by
    obtain ⟨p,hp,hk⟩ := hq
    rw [← hk] at hv
    simp [Path.omitNode] at hv
  rcases hu i with ha|ha
  · exact aux _ ha hi
  exact aux _ ha (by simpa using hi)

end Full
end UniqueShortestPaths.Twist
end

noncomputable section
namespace UniqueShortestPaths.Twist
open Set
open scoped Classical
variable {V I : Type*} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {T A : Set (Path V)} [Fintype I] [Fintype V]

namespace Full

theorem weaken (hs : SetStrong (saturate A)) : SetStrong A := by
  obtain ⟨E,w,hw⟩ := hs
  exact ⟨E,w,fun p hp => hw p (.inl hp)⟩

theorem strict (h : Full b y) (ht : Subsystem (range C) T) :
    T = range C ∨ SetStrong T := by
  induction ht with
  | refl => exact .inl rfl
  | @subset A B _ hb ih =>
    rcases ih with rfl|hs
    · by_cases hn : SetStrong (saturate B)
      · exact .inr (weaken hn)
      have he := h.select (T := B) (fun _ hp => .inl (hb hp)) hn
      left
      apply Set.Subset.antisymm hb
      rintro p ⟨i,rfl⟩
      have hm : C i ∈ saturate B := he.symm ▸ (show C i ∈ saturate (range C) from .inl (mem_range_self _))
      exact Or.resolve_right hm fun h' => h.no_reverse i (hb h')
    exact .inr (theorem_1_4 hs (.subset .refl hb))
  | @split A p q r _ hr he hj hp hq ih =>
    right
    rcases ih with rfl|hs
    · apply weaken
      apply h.lower (.inl hr) he hj hp hq
      rintro x (hx|hx|hx)
      · exact .inl hx
      · exact .inr (.inl hx)
      refine .inr (.inr ⟨.inl hx.1,?_⟩)
      rintro (he|he)
      · exact hx.2 he
      obtain ⟨i,rfl⟩ := hr
      exact h.no_reverse i ((show x = (C i).reverse from he) ▸ hx.1)
    exact theorem_1_4 hs (.split .refl hr he hj hp hq)
  | delete v _ ih =>
    right
    rcases ih with rfl|hs
    · exact weaken (h.remove (fun _ hp => .inl hp) v)
    exact theorem_1_4 hs (.delete v .refl)

theorem ustrict (h : Full b y) (ht : USubsystem (range C) T) :
    saturate T = saturate (range C) ∨ SetStrong (saturate T) := by
  induction ht with
  | refl => exact .inl rfl
  | @choose A B _ hb ih =>
    rcases ih with he|hs
    · by_cases hn : SetStrong (saturate B)
      · exact .inr hn
      exact .inl (h.select (he ▸ hb) hn)
    exact .inr (u_inherit hs (.choose .refl hb))
  | @split A p q r _ hr he hj hp hq ih =>
    right
    rcases ih with hh|hs
    · have hi : A ⊆ saturate (range C) := fun x hx => by rw [← hh]; exact .inl hx
      apply h.lower (hi hr) he hj hp hq
      rintro x (hx|hx|hx)
      · exact .inl hx
      · exact .inr (.inl hx)
      exact .inr (.inr ⟨hi hx.1,hx.2⟩)
    exact u_inherit hs (.split .refl hr he hj hp hq)
  | @delete A v _ ih =>
    right
    rcases ih with hh|hs
    · exact h.remove (T := A) (fun x hx => by rw [← hh]; exact .inl hx) v
    exact u_inherit hs (.delete v .refl)

end Full
end UniqueShortestPaths.Twist
end

/-! Compare with all embedded surface decompositions. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Set Surface
open scoped Classical
universe u v w
variable {V : Type v} {I : Type u} {C G : I → Path V} {b : Pairing C G} {n : ℕ}
  {y : V → Fin n} {U J : Type*} {A B : J → Path U}

theorem reflect (k : U ↪ V) (p : Path U) :
    p.relabel k ∈ imagePaths A k ↔ p ∈ range A := by
  constructor
  · rintro ⟨i,he⟩
    refine ⟨i,Path.nodes_inj (List.map_injective_iff.mpr k.injective ?_)⟩
    rw [← Path.relabel_nodes,← Path.relabel_nodes]
    exact congrArg Path.nodes he
  rintro ⟨i,rfl⟩
  exact ⟨i,rfl⟩

theorem ureflect (k : U ↪ V) (p : Path U) :
    p.relabel k ∈ saturate (imagePaths A k) ↔ p ∈ saturate (range A) := by
  have hx : (p.relabel k).reverse = p.reverse.relabel k := Path.nodes_inj (by simp)
  simp only [saturate,mem_ofPred_eq,hx,reflect]

theorem Full.surj (h : Full b y) (k : U ↪ V) (he : saturate (imagePaths A k) = saturate (range C)) :
    Function.Surjective k := by
  intro x
  obtain ⟨i,hi⟩ := h.used x
  have hx : C i ∈ saturate (imagePaths A k) := by rw [he]; exact .inl (mem_range_self i)
  rcases hx with ⟨j,hj⟩|⟨j,hj⟩
  · rw [← hj,Path.relabel_nodes,List.mem_map] at hi
    obtain ⟨z,_,hz⟩ := hi
    exact ⟨z,hz⟩
  have hz : x ∈ (C i).reverse.nodes := by simpa using hi
  rw [← hj,Path.relabel_nodes,List.mem_map] at hz
  obtain ⟨z,_,hz⟩ := hz
  exact ⟨z,hz⟩

variable [Fintype V] [Fintype I]

theorem Full.minimal (h : Full b y) : ¬ Smaller.{v,w} (range C) := by
  rintro ⟨J,U,E,X,top,A,B,d,k,ho,hd,ht,hn⟩
  rcases h.strict ht with he|hs
  · exact hn.elim (fun hx => hx he) fun hx => hx (h.surj (A := A) k (congrArg saturate he))
  have hne : imagePaths A k ≠ imagePaths B k := by
    intro he
    apply hd
    ext p
    rw [← reflect k,← reflect (A := B) k,he]
  exact (d.directed ho k hs hne).1 .refl

theorem Full.uminimal (h : Full b y) : ¬ USmaller.{v,w} (range C) := by
  rintro ⟨J,U,E,X,top,A,B,d,k,ho,hd,ht,hn⟩
  rcases h.ustrict ht with he|hs
  · exact hn.elim (fun hx => hx he) fun hx => hx (h.surj k he)
  have hne : saturate (imagePaths A k) ≠ saturate (imagePaths B k) := by
    intro he
    apply hd
    ext p
    rw [← ureflect k,← ureflect (A := B) k,he]
  exact (d.undirected ho k hs hne).1 .refl

end UniqueShortestPaths.Twist
