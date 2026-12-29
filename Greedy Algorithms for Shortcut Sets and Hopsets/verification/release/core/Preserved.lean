import Live

namespace ShortcutRAM.Cache
open E Cmd
variable {c : Config} {m t : Mem} {src y v z k : Nat} {rank : Nat → Nat}

/-- Contract only on the output of preprocessing. Original labels are
used for all table addresses. -/
structure Initial (c : Config) (m : Mem) (rank : Nat → Nat) : Prop
    extends InputRows c m rank where
  ordered : ∀ u < c.n, ∀ v < c.n, Eligible c m u v → rank u < rank v
  bits : ∀ b, (b=1 ∨ b=13 ∨ b=19) → ∀ j, rd m b j ≤ 1

structure Extends (c : Config) (m t : Mem) : Prop where
  static : ∀ b, Frozen b → ∀ j, rd t b j = rd m b j
  threshold : register t 2 = register m 2
  changeAt : ∀ j, rd t 13 j = rd m 13 j ∨
    (rd t 13 j = 1 ∧ ∃ u < c.n, ∃ v < c.n, Eligible c m u v ∧ u*c.n+v = j)

theorem via_test (h : Room c) (bits : ∀ b, (b=1 ∨ b=13 ∨ b=19) → ∀ j, rd m b j ≤ 1)
    {s u v : Nat} (hs : s < c.n) (hu : u < c.n) (hv : v < c.n) :
    via c m s u v ↔
      (rd m 1 (u*c.n+v) ≠ 0 ∨ rd m 13 (u*c.n+v) ≠ 0) ∧
      (word c (rd m 10 u) = word c (rd m 10 v) ∨ word c (rd m 10 v) = 0 ∨
        rd m 19 (s*c.n+v) ≠ 0) := by
  have es : (lit s).eval c m = s := h.fits (by omega)
  have eu : (lit u).eval c m = u := h.fits (by omega)
  have ev : (lit v).eval c m = v := h.fits (by omega)
  have a := bits 1 (by decide) (u*c.n+v)
  have b := bits 13 (by decide) (u*c.n+v)
  have d := bits 19 (by decide) (s*c.n+v)
  have read1 : (edge (lit u) (lit v)).eval c m = rd m 1 (u*c.n+v) := by
    unfold edge
    rw [E.eval,eval_index h hu hv eu ev,h.fits (by omega : rd m 1 (u*c.n+v) ≤ _+4*c.n*c.n*c.n)]
  have read2 : (chosen (lit u) (lit v)).eval c m = rd m 13 (u*c.n+v) := by
    unfold chosen
    rw [E.eval,eval_index h hu hv eu ev,h.fits (by omega : rd m 13 (u*c.n+v) ≤ _+4*c.n*c.n*c.n)]
  have read3 : (need (lit s) (lit v)).eval c m = rd m 19 (s*c.n+v) := by
    unfold need
    rw [E.eval,eval_index h hs hv es ev,h.fits (by omega : rd m 19 (s*c.n+v) ≤ _+4*c.n*c.n*c.n)]
  let A := rd m 1 (u*c.n+v) + rd m 13 (u*c.n+v)
  let B := (if word c (rd m 10 u) = word c (rd m 10 v) then 1 else 0) +
    (if word c (rd m 10 v) = 0 then 1 else 0)
  let D := B+rd m 19 (s*c.n+v)
  have hB : B ≤ 2 := by unfold B; split <;> split <;> omega
  have hD : D ≤ 3 := by unfold D; omega
  have hA : A ≤ 2 := by unfold A; omega
  have prod := Nat.mul_le_mul hA hD
  have feq (p q : Nat) :
      word c (if p=q then 1 else 0) = if p=q then 1 else 0 :=
    h.fits (by split <;> omega)
  have col (x : Nat) (hx : x < c.n) : (color (lit x)).eval c m = word c (rd m 10 x) := by
    unfold color; rw [E.eval,E.eval,h.fits (by omega : x ≤ _+4*c.n*c.n*c.n)]
  have predEq : (allowed (lit s) (lit u) (lit v)).eval c m = D := by
    have zero : (0:E).eval c m = 0 := h.fits (x:=0) (by omega)
    unfold allowed
    rw [evaladd,evaladd,read3,E.eval,E.eval,col u hu,col v hv,zero]
    simp only [Op.apply,feq]
    change word c (word c B+rd m 19 (s*c.n+v)) = D
    rw [h.fits (by omega : B ≤ _+4*c.n*c.n*c.n)]
    exact h.fits (by omega : D ≤ _+4*c.n*c.n*c.n)
  unfold via admitted
  rw [evalmul,evaladd,read1,read2,predEq]
  change word c (word c A * D) ≠ 0 ↔ _
  rw [h.fits (by omega : A ≤ _+4*c.n*c.n*c.n),
    h.fits (by omega : A*D ≤ _+4*c.n*c.n*c.n)]; simp only [ne_eq,Nat.mul_eq_zero]
  unfold D B A
  split <;> split <;> omega

theorem Extends.bits (F : Extends c m t) (H : Initial c m rank) :
    ∀ b, (b=1 ∨ b=13 ∨ b=19) → ∀ j, rd t b j ≤ 1 := by
  intro b hb j
  have := H.bits b hb j
  rcases hb with rfl|rfl|rfl
  · rw [F.static 1 (by unfold Frozen; decide)]; assumption
  · rcases F.changeAt j with hh|hh <;> omega
  · rw [F.static 19 (by unfold Frozen; decide)]; assumption

theorem Extends.edge (F : Extends c m t) (h : Room c) (H : Initial c m rank)
    {s u v : Nat} (hs : s < c.n) (hu : u < c.n) (hv : v < c.n) :
    (via c m s u v → via c t s u v) ∧
    (via c t s u v → via c m s u v ∨ Eligible c m u v) := by
  rw [via_test h H.bits hs hu hv,via_test h (F.bits H) hs hu hv,
    F.static 1 (by unfold Frozen; decide),F.static 10 (by unfold Frozen; decide),
    F.static 10 (by unfold Frozen; decide),F.static 19 (by unfold Frozen; decide)]
  rcases F.changeAt (u*c.n+v) with same|⟨one,x,hx,y,hy,he,hxy⟩
  · rw [same]; exact ⟨id,Or.inl⟩
  obtain ⟨rfl,rfl⟩ := (distinct hy hv).mp hxy
  exact ⟨fun ⟨_,hb⟩ => ⟨.inr (by omega),hb⟩,fun _ => .inr he⟩

theorem Extends.route (F : Extends c m t) (h : Room c) (H : Initial c m rank)
    (hs : src < c.n) (hy : y < c.n) (r : Route c m src y v z) :
    ∃ w, Route c t src y v w := by
  induction r with
  | atStart => exact ⟨_,.atStart⟩
  | next prev hv he ih =>
    obtain ⟨_,hw⟩ := ih
    exact ⟨_,.next hw hv ((F.edge h H hs (prev.end_lt hy) hv).1 he)⟩

theorem Extends.preserve (F : Extends c m t) (h : Room c) (H : Initial c m rank) :
    Initial c t rank := by
  have st : ∀ j, order c t j = order c m j := fun j => by
    unfold order; rw [F.static 3 (by unfold Frozen; decide)]
  have im (a b) : Important c t a b → Important c m a b := by
    unfold Important; rw [F.static 19 (by unfold Frozen; decide)]; exact id
  refine ⟨⟨?_,?_,?_,?_⟩,?_,F.bits H⟩
  · intro s hs
    have G := H.topo s hs
    refine ⟨fun j hj => by rw [st]; exact G.inside _ hj,G.bound,
      fun j hj => (st _).trans (G.inverse _ hj),?_⟩
    intro a ha b hb he
    exact ((F.edge h H hs ha hb).2 he).elim (G.strict a ha b hb) (H.ordered a ha b hb)
  · intro s hs j hj he
    obtain ⟨_,hr⟩ := H.paths _ hs _ hj (im _ _ he)
    exact F.route h H hs hs hr
  · intro s hs j hj he
    rw [F.static 2 (by unfold Frozen; decide)]
    exact H.reaches _ hs _ hj (im _ _ he)
  · rw [F.threshold]; exact H.positive
  · intro a ha b hb he
    apply H.ordered a ha b hb
    unfold Eligible at he
    rw [F.static 2 (by unfold Frozen; decide)] at he
    exact he

theorem round_grows (h : Room c) (H : Initial c (before c k) rank) :
    Extends c (before c k) (before c (k+1)) := by
  refine ⟨?_,?_,?_⟩
  · intro b hd j
    have step : (states c (k+1)).1 = act c stage (before c k) := rfl
    unfold before setReg
    rw [read_other (Ne.symm (unaffected hd).2),step,frame _ _ _ (unaffected hd).1]
    rfl
  · unfold before
    rw [get_other h (by decide) (by decide)]
    exact reg_fixed h stage (before c k) (by decide +kernel)
  intro j
  have e (i : Nat) : rd (before c i) 13 j = rd (states c i).1 13 j :=
    read_other (by decide : 0%256 ≠ 13%256)
  rw [e,e]
  by_cases hr : ready c k
  · have pass := one_round h k hr (rows_safe h H.toInputRows)
    by_cases hl : live c (snapshot c k)
    · obtain ⟨u,v,hh⟩ := pass.1 hl
      rw [hh.insert]
      split
      · rename_i hj
        refine .inr ⟨rfl,u,hh.first.row,v,hh.first.col,?_,hj⟩
        have he := hh.first.valid
        unfold Eligible tested snapshot at he
        rw [frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel)] at he
        exact he
      exact .inl rfl
    exact .inl (pass.2 hl _ (Nat.lt_succ_self _) j)
  · have no : (r 8).eval c (before c k) = 0 := by unfold ready at hr; omega
    rw [at_pass,ite_eq_left no,e]
    exact .inl rfl

theorem all_rows (h : Room c) (H : Initial c (start c) rank) (k : Nat) :
    Initial c (before c k) rank := by
  induction k with
  | zero =>
    refine Extends.preserve ?_ h H
    exact ⟨fun b hd _ => read_other (Ne.symm (unaffected hd).2),
      get_other h (by decide : 14 ≤ 64) (by decide : 14 ≠ 2),
      fun _ => .inl (read_other (by decide : 0%256 ≠ 13%256))⟩
  | succ k ih => exact (round_grows h ih).preserve h ih

theorem greedy_from_preprocessing (h : Room c) (H : Initial c (start c) rank)
    (k : Nat) (hk : k < passes c) (hr : ready c k) :
    (live c (snapshot c k) → ∃ u v, RecordsChoice c k u v) ∧
    (¬live c (snapshot c k) → Encodes c (states c k).1 (run c.n c.input).1) := by
  have hr' := verified_round h (all_rows h H k).toInputRows hr
  exact ⟨hr'.1,hr'.2 hk⟩

end ShortcutRAM.Cache
