import UniqueShortestPaths.DualLift

/-! Obtaining the hypotheses of the cyclic rematching from arbitrary
simple consistent input. Balanced positive weights on the first sheet
lift imply irreducibility on every connected component. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport Simplify Finset
open scoped Classical
universe u v t
variable {V : Type v} {I : Type u} {P Q : I → Path V}

def Equal (m : Pairing P Q) (w : Side P → ℕ) :=
  ∀ i, (∑ j, w ⟨i,j⟩) = ∑ j, w (m.matchSide.symm ⟨i,j⟩)

theorem restrict {m : Pairing P Q} {w : Side P → ℕ} (h : Equal m w)
    (A : Set I) (ha : m.Closed A) :
    Equal (m.restrict A ha) (fun d => w ⟨d.1.val,d.2⟩) := fun i => h i.val

theorem irred [Fintype I] {m : Pairing P Q} {w : Side P → ℕ} (h : Equal m w)
    (hp : ∀ d, 0 < w d) (hc : m.Connected) : Irreducible (spine P) (partner m) := by
  intro A hn hh
  refine hc A (fun d => ⟨?_,hh d⟩) hn
  intro hd
  by_contra hne
  let u := fun e : Side P => if e.1 ∈ A then w e else 0
  let v := fun e : Side Q => if e.1 ∈ A then w (m.matchSide.symm e) else 0
  have he : ∑ e, u e = ∑ e, v e := by
    rw [Fintype.sum_sigma,Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simpa [u,v,hi] using h i
    simp [u,v,hi]
  have step (e : Side P) : v (m.matchSide e) ≤ u e := by
    by_cases ht : (m.matchSide e).1 ∈ A
    · have hx : e.1 ∈ A := hh e ht
      simp [v,u,ht,hx]
    simp [v,ht]
  have lt : ∑ e, v (m.matchSide e) < ∑ e, u e := by
    apply sum_lt_sum (fun e _ => step e)
    exact ⟨d,mem_univ _,by simp [v,u,hne,hd,hp d]⟩
  rw [Equiv.sum_comp m.matchSide v,he] at lt
  exact (lt_irrefl _ lt)

variable {n : ℕ} [NeZero n]

def liftedWeight (w : Side P → ℕ) (d : Side (Sheets.lifted (n := n) w)) :=
  w (Sheets.slot w d).1

theorem same_total (w : Side P → ℕ) (x : I × Fin n) :
    (∑ j, liftedWeight w ⟨x,j⟩) = ∑ j, w ⟨x.1,j⟩ := by
  let f := fun j => Sheets.mark w (n := n) ⟨x,j⟩
  let e := finCongr (Path.slots f)
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

theorem equal_up (m : Pairing P Q) {w : Side P → ℕ} (he : Equal m w) :
    Equal (Sheets.liftPair (n := n) m w he) (liftedWeight w) := by
  let t := w ∘ m.matchSide.symm
  let m' := Sheets.liftPair (n := n) m w he
  have same (d : Side (Sheets.lifted (n := n) t)) :
      liftedWeight w (m'.matchSide.symm d) = liftedWeight t d := by
    simp [liftedWeight,m',Sheets.liftPair,t]
  intro i
  rw [same_total,he]
  exact (same_total t i).symm.trans (sum_congr rfl fun j _ => (same _).symm)

variable {J : Type t} {S : J → Path V}

structure Board (S : J → Path V) (K W : Type*) where
  P : K → Path W
  Q : K → Path W
  b : Pairing P Q
  over : W → V
  left : ∀ i, (P i).relabel over ∈ Set.range S
  right : ∀ i, (Q i).relabel over ∉ Set.range S
  color : ∀ i, (P i).Simple ∧ 3 ≤ (P i).nodes.length
  gray : ∀ i, (Q i).Simple ∧ 3 ≤ (Q i).nodes.length

theorem first_board [Fintype V] [Fintype I] [Nonempty I] (m : Pairing P Q)
    (hir : Irreducible (spine P) (partner m))
    (hi : Set.range P ⊆ Set.range S) (ho : ∀ i, Q i ∉ Set.range S)
    (hl : ∀ i, 3 ≤ (P i).nodes.length) (hr : ∀ i, 3 ≤ (Q i).nodes.length) :
    ∃ (K : Type u) (_ : Fintype K) (_ : Nonempty K) (W : Type v) (_ : Fintype W)
      (a : Board S K W), Irreducible (spine a.P) (partner a.b) := by
  obtain ⟨w,hp,he⟩ := m.heights hir
  let n := (∑ i, ∑ j, w ⟨i,j⟩) + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hb (i : I) : (∑ j, w ⟨i,j⟩) < n :=
    Nat.lt_succ_of_le (single_le_sum (f := fun i => ∑ j, w ⟨i,j⟩)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  let t := w ∘ m.matchSide.symm
  have ht (i : I) : (∑ j, t ⟨i,j⟩) < n := by
    rw [← show (∑ j, w ⟨i,j⟩) = ∑ j, t ⟨i,j⟩ from he i]
    exact hb i
  let b := Sheets.liftPair (n := n) m w he
  obtain ⟨A,hA,hne,conn⟩ := b.component
  let a : Board S A (V × Fin n) :=
    ⟨_,_,b.restrict A hA,Prod.fst,
      fun k => by rw [Sheets.image]; exact hi (Set.mem_range_self _),
      fun k => by rw [Sheets.image]; exact ho _,
      fun k => ⟨Sheets.simple w hp hb k.val,
        by rw [length_of (Sheets.image w k.val)]; exact hl _⟩,
      fun k => ⟨Sheets.simple t (fun _ => hp _) ht k.val,
        by rw [length_of (Sheets.image t k.val)]; exact hr _⟩⟩
  exact ⟨A,inferInstance,hne.to_subtype,_,inferInstance,a,
    irred (restrict (equal_up m he) A hA) (fun _ => hp _) conn⟩

variable [Fintype V] [Fintype J]

theorem prepare (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (hl : ∀ j, 3 ≤ (S j).nodes.length) (hn : ¬ Strong S) :
    ∃ (K : Type (max t v)) (_ : Fintype K) (_ : Nonempty K) (W : Type v) (_ : Fintype W)
      (a : Board S K W), Irreducible (spine a.P) (partner a.b) := by
  obtain ⟨g,hi,ho⟩ := sew_witness hs hc hn
  have hp (i) : ((g.P i).relabel id).Simple := by
    obtain ⟨j,hj⟩ := hi (Set.mem_range_self i)
    rw [Path.relabel_id,← hj]; exact hs j
  have hd (i) : (g.Q i).relabel id ≠ (g.P i).relabel id := by
    simp only [Path.relabel_id]
    exact fun eq => ho i (hi ⟨i,eq.symm⟩)
  obtain ⟨M,_,_,k,R,b,had,hir⟩ := core hp (valid g.pairing hp hd)
  have sub : Set.range (g.P ∘ k) ⊆ Set.range S := by rintro _ ⟨i,rfl⟩; exact hi ⟨k i,rfl⟩
  have cover : imagePaths (g.P ∘ k) id ⊆ Set.range S := by
    simpa only [imagePaths,Path.relabel_id] using sub
  have hg := gray b hs hc cover had.2.2
  refine first_board b hir sub ?_ ?_ (fun i => (hg i).1)
  · intro i
    simpa using (hg i).2
  intro i
  obtain ⟨j,hj⟩ := sub (Set.mem_range_self i)
  rw [← hj]
  exact hl j

end UniqueShortestPaths.Twist
end


/-! Exact short walks. Forward traversal is read from the sheet displacement.
The argument allows an undirected walk to reverse arbitrary occurrences. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport Finset
open scoped Classical Fin.NatCast
variable {I U D : Type*} {a b : D → I} {w : D → ℕ} {n : ℕ} [NeZero n]

theorem replace_charge [Fintype D] (h : Clean a b) (ha : Branch a)
    (he : Exact a b w) : Function.Injective w := by
  intro d e hw
  by_contra hne
  let i := a d
  let c := fun s => if s = d then 0 else mark a i s + if s = e then 1 else 0
  have eq : cost w c + w d = cost w (mark a i) + w e := by
    have one (k : D) : w k = ∑ t, if t = k then w t else 0 := by simp
    unfold cost
    conv_lhs => rhs; rw [one d]
    conv_rhs => rhs; rw [one e]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s = d
    · subst s; simp [c,mark,i,hne]
    by_cases ht : s = e
    · subst s; simp [c,hs,add_mul]
    simp [c,hs,ht]
  rw [hw] at eq
  rcases he i c (Nat.add_right_cancel eq) with hc|hc
  · have hd := congrFun hc d
    simp [mark,c,i] at hd
  have hs : ∃ s, a s = i ∧ s ≠ d := by
    obtain ⟨s,t,hs,ht,hst⟩ := ha i
    by_cases hsd : s = d
    · exact ⟨t,ht,fun eq => hst (hsd.trans eq.symm)⟩
    exact ⟨s,hs,hsd⟩
  obtain ⟨s,hs,hsd⟩ := hs
  have hn : b s ≠ i := fun e => h.loopless s (hs.trans e.symm)
  have hh := congrFun hc s
  simp [c,mark,hsd,hs,hn] at hh

def span (y : U → Fin n) (x z : U) := (y z - y x).val
def dist (y : U → Fin n) (x z : U) := min (span y x z) (span y z x)

theorem advance (y : U → Fin n) {x z : U} {k : ℕ}
    (he : y z = y x + ↑k) (hk : k + k < n) :
    span y x z = k ∧ dist y x z = k := by
  have h : span y x z = k := by
    unfold span
    rw [he,add_sub_cancel_left]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h,?_⟩
  unfold dist
  rw [h,min_eq_left]
  by_contra! ht
  have hu : (↑(span y z x + k) : Fin n) = 0 := by
    rw [Nat.cast_add]
    have hs : (↑(span y z x) : Fin n) = y x - y z := by simp [span]
    rw [hs,he]; abel
  have hx := congrArg Fin.val hu
  change (span y z x + k) % n = 0 at hx
  rw [Nat.mod_eq_of_lt (by omega)] at hx
  omega

def length (y : U → Fin n) (q : Path U) :=
  ∑ k : Fin q.sides.length, dist y (q.sides.get k).1 (q.sides.get k).2

def Forward (step : D → U → U → Prop) (p : Path U) :=
  ∀ e ∈ p.sides, ∃ d, step d e.1 e.2

def AnyWay (step : D → U → U → Prop) (p : Path U) :=
  ∀ e ∈ p.sides, (∃ d, step d e.1 e.2) ∨ (∃ d, step d e.2 e.1)

variable {step : D → U → U → Prop} {y : U → Fin n}

omit [NeZero n] in
theorem length_step (x : U) (q : Path U) :
    length y (.step x q) = dist y x q.source + length y q := by
  let g := fun e : U × U => dist y e.1 e.2
  change (∑ k, g ((Path.step x q).sides.get k)) = _ + ∑ k, g (q.sides.get k)
  rw [Path.sum_get,Path.sum_get]
  rfl

theorem walk_bounds (inc : ∀ {d x z}, step d x z → y z = y x + ↑(w d))
    (small : ∀ d, w d + w d < n) (pos : ∀ d, 0 < w d)
    {q : Path U} (h : AnyWay step q) :
    ∃ l r : ℕ, length y q = l + r ∧ y q.target + ↑r = y q.source + ↑l ∧
      (r = 0 → Forward step q) := by
  induction q with
  | last =>
    exact ⟨0,0,by simp [length,Path.sides],rfl,fun _ => by simp [Forward,Path.sides]⟩
  | step x q ih =>
    have hh := h (x,q.source) (List.mem_cons_self)
    obtain ⟨l,r,hl,he,hf⟩ := ih (fun e hm => h e (List.mem_cons_of_mem _ hm))
    rw [length_step,Path.target,Path.source,hl]
    rcases hh with ⟨d,hd⟩ | ⟨d,hd⟩
    · have eq := inc hd
      have ht := (advance y eq (small d)).2
      refine ⟨w d + l,r,by rw [ht,add_assoc],?_,?_⟩
      · rw [he,eq,Nat.cast_add,add_assoc]
      intro hr e hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨d,hd⟩
      exact hf hr e hm
    have eq := inc hd
    have ht := (advance y eq (small d)).2
    refine ⟨l,w d + r,?_,?_,?_⟩
    · rw [show dist y x q.source = dist y q.source x from min_comm _ _,ht]; omega
    · rw [Nat.cast_add,eq,add_comm (w d : Fin n),← add_assoc,he]
      abel
    intro hr
    have := pos d
    omega

theorem must_follow (inc : ∀ {d x z}, step d x z → y z = y x + ↑(w d))
    (small : ∀ d, w d + w d < n) (pos : ∀ d, 0 < w d)
    {q : Path U} (h : AnyWay step q) {k : ℕ} (hs : k + k < n)
    (he : y q.target = y q.source + ↑k) (hl : length y q ≤ k) :
    Forward step q ∧ length y q = k := by
  obtain ⟨l,r,hu,hv,hf⟩ := walk_bounds (w := w) (step := step) (y := y) @inc small pos h
  rw [he,add_assoc,← Nat.cast_add] at hv
  have hh := congrArg Fin.val (add_left_cancel hv)
  change (k + r) % n = l % n at hh
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
  exact ⟨hf (by omega),by omega⟩

/-- Coincidence of equal-cost walks with a deterministic family of sides
does not depend on choosing a particular word for repeated vertices. -/
theorem same_walk {R : U → U → Prop} (det : ∀ {x z z'}, R x z → R x z' → z = z')
    (pos : ∀ {x z}, R x z → 0 < dist y x z) {p q : Path U}
    (hp : ∀ e ∈ p.sides, R e.1 e.2) (hq : ∀ e ∈ q.sides, R e.1 e.2)
    (hs : p.source = q.source) (hl : length y p = length y q) : p = q := by
  induction p generalizing q with
  | last a =>
    cases q with
    | last b => exact congrArg Path.last hs
    | step b q =>
      have he : 0 < dist y b q.source := pos (hq (b,q.source) List.mem_cons_self)
      rw [length_step,show length y (.last a) = 0 by simp [length,Path.sides]] at hl
      omega
  | step a p ih =>
    have hp' : R a p.source := hp (a,p.source) List.mem_cons_self
    cases q with
    | last b =>
      have he := pos hp'
      rw [length_step,show length y (.last b) = 0 by simp [length,Path.sides]] at hl
      omega
    | step b q =>
      change a = b at hs
      subst b
      have eq : p.source = q.source := det hp' (hq (a,q.source) List.mem_cons_self)
      rw [length_step,length_step,eq] at hl
      exact congrArg (Path.step a) (ih (fun e he => hp e (List.mem_cons_of_mem _ he))
        (fun e he => hq e (List.mem_cons_of_mem _ he)) eq (Nat.add_left_cancel hl))

variable [Fintype D]

def Along (step : D → U → U → Prop) (a : D → I) (i : I) (p : Path U) :=
  ∀ e ∈ p.sides, ∃ d, a d = i ∧ step d e.1 e.2

def singleStep (step : D → U → U → Prop) (a : D → I) :=
  ∀ {d e x z z'}, a d = a e → step d x z → step e x z' → z = z'

omit [Fintype D] in
theorem along_eq (inc : ∀ {d x z}, step d x z → y z = y x + ↑(w d))
    (small : ∀ d, w d + w d < n) (pos : ∀ d, 0 < w d)
    (hs : singleStep step a) {p q : Path U} {i : I}
    (hp : Along step a i p) (hq : Along step a i q)
    (hx : p.source = q.source) (hl : length y p = length y q) : p = q := by
  apply same_walk (R := fun x z => ∃ d, a d = i ∧ step d x z) _ _ hp hq hx hl
  · rintro x z z' ⟨d,hd,hd'⟩ ⟨e,he,he'⟩
    exact hs (hd.trans he.symm) hd' he'
  rintro x z ⟨d,_,hd⟩
  rw [(advance y (inc hd) (small d)).2]
  exact pos d

theorem classify_walk (inc : ∀ {d x z}, step d x z → y z = y x + ↑(w d))
    (small : ∀ d, w d + w d < n) (he : Exact a b w)
    {p : Path U} {i : I} (hp : Forward step p)
    (hl : length y p = cost w (mark a i)) :
    Along step a i p ∨ Along step b i p := by
  choose r hr using fun j => hp (p.sides.get j) (List.get_mem _ _)
  let c (d : D) := ∑ j, if r j = d then (1 : ℕ) else 0
  have eq : cost w c = length y p := by
    simp only [cost,c,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [(advance y (inc (hr j)) (small (r j))).2]
    simp
  have key (f : D → I) (ht : c = mark f i) : Along step f i p := by
    intro e hm
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    refine ⟨r j,?_,hr j⟩
    have hh : 0 < c (r j) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,by simp⟩
    by_contra hn
    simp [ht,mark,hn] at hh
  exact (he i c (eq.trans hl)).imp (key a) (key b)

theorem short_walk (inc : ∀ {d x z}, step d x z → y z = y x + ↑(w d))
    (small : ∀ d, w d + w d < n) (pos : ∀ d, 0 < w d)
    (he : Exact a b w) (hu : singleStep step a) (hv : singleStep step b)
    {p q r : Path U} {i : I} (hp : Along step a i p) (hq : Along step b i q)
    (hl : length y p = cost w (mark a i)) (hl' : length y q = length y p)
    (hb : length y p + length y p < n)
    (hy : y p.target = y p.source + ↑(length y p))
    (hx : p.source = q.source) (hr : AnyWay step r)
    (hs : p.source = r.source) (ht : p.target = r.target)
    (hm : length y r ≤ length y p) : r = p ∨ r = q := by
  obtain ⟨hf,heq⟩ := must_follow (w := w) (step := step) (y := y) @inc small pos hr hb (by rw [← ht,← hs]; exact hy) hm
  rcases classify_walk (w := w) (step := step) (y := y) @inc small he hf (heq.trans hl) with ha|ha
  · exact .inl (along_eq (w := w) (step := step) (y := y) @inc small pos hu ha hp hs.symm heq)
  exact .inr (along_eq (w := w) (step := step) (y := y) @inc small pos hv ha hq (hs.symm.trans hx) (heq.trans hl'.symm))

end UniqueShortestPaths.Twist
