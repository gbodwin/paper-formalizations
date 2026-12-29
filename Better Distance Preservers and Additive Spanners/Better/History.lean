import Better.Completion
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

noncomputable abbrev Initial.region (I : Initial G H a b D E K F Q₀ Z) (c : V) :=
  ball G c (2*I.R c)

/-- Orient a pair from the lower priority value. Equal priorities allow either direction. -/
structure OrderPlan (I : Initial G H a b D E K F Q₀ Z) where
  key : V → ℕ
  owner : V → V
  chosen : ∀ x, Free G I.B x → owner x ∈ I.C ∧ x ∈ I.region (owner x)
  best : ∀ x, Free G I.B x → ∀ c ∈ I.C, x ∈ I.region c → key (owner x) ≤ key c

theorem plan_for (I : Initial G H a b D E K F Q₀ Z) (key : V → ℕ) :
    ∃ W : OrderPlan I, W.key = key := by
  classical
  have pick (x : V) : ∃ d : V, Free G I.B x →
      (d ∈ I.C ∧ x ∈ I.region d) ∧ ∀ c ∈ I.C, x ∈ I.region c → key d ≤ key c := by
    by_cases h : Free G I.B x
    · obtain ⟨c,hc,hx⟩ := (I.cover x).resolve_right (not_not.mpr h)
      let S := I.C.filter fun u => x ∈ I.region u
      have ne : S.Nonempty := ⟨c,mem_filter.mpr ⟨hc,ball_mono (by omega) hx⟩⟩
      obtain ⟨d,hd,best⟩ := exists_min_image S key ne
      exact ⟨d,fun _ => ⟨mem_filter.mp hd,fun _ hi hu => best _ (mem_filter.mpr ⟨hi,hu⟩)⟩⟩
    exact ⟨x,fun fx => (h fx).elim⟩
  choose own h using pick
  exact ⟨⟨key,own,fun x f => (h x f).1,fun x f => (h x f).2⟩,rfl⟩

def Track.Avoid (t : Track I x y n) : Prop :=
  ∀ i < n, ∀ c r, (c,r) ∈ I.B → t.w.atV i ∈ ball G c r →
    t.w.atV (i+1) ∈ ball G c r → H.Adj (t.w.atV i) (t.w.atV (i+1))

theorem choose_track (I : Initial G H a b D E K F Q₀ Z) (hb : 0 < b)
    (fx : Free G I.B x) (fy : Free G I.B y) (d : G.edist x y = n) :
    ∃ t : Track I x y n, t.Avoid := by
  obtain ⟨w,av⟩ := lemma_seventeen I.sub I.guardB fx fy d
  obtain ⟨Q,legal,ord,cover,_,inj⟩ :=
    lemma_eighteen d w av (fun v hv => (pow_pos hb 3).trans_le (I.radius v hv).1) I.cover
  exact ⟨⟨w,Q,d,fun q hq => (legal q hq).1,fun q hq => (legal q hq).2,ord,cover,inj⟩,av⟩

/-- Histories record every purchase. Queries that leave the ledger unchanged
are omitted. Each transition tests the current weighted graph. -/
inductive Generated (I : Initial G H a b D E K F Q₀ Z) (W : OrderPlan I) : Ledger V → Prop
  | empty : Generated I W (fun _ => ∅)
  | buy {P : Ledger V} {x y : V} {n : ℕ} (prev : Generated I W P) (t : Track I x y n)
      (fx : Free G I.B x) (fy : Free G I.B y)
      (order : W.key (W.owner x) ≤ W.key (W.owner y)) (av : t.Avoid)
      (viol : ¬Price G H P x y (n+allowance b D F)) : Generated I W (t.buy P)

variable {W : OrderPlan I}

theorem Generated.valid (run : Generated I W P) : I.Valid P := by
  induction run with
  | empty => intro c p hp; simp at hp
  | buy _ t _ _ _ _ _ ih => exact t.valid_buy ih

theorem Generated.bounded (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z)
    (bal : 8*Fintype.card V ≤ b^3*Z*Q₀^2) : I.Bounded (standard I hb hz bal) P := by
  induction run with
  | empty => intro c; simp
  | buy _ t _ _ _ _ viol ih => exact t.keep_bound _ viol ih

def Ready (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) (x y : V) :=
  Free G I.B x → Free G I.B y → ∀ n : ℕ, G.edist x y = n →
    Price G H P x y (n+allowance b D F)

theorem Ready.flip (h : Ready I P x y) : Ready I P y x := by
  intro fy fx n d
  exact (h fx fy n (by rwa [SimpleGraph.edist_comm])).rev

theorem Generated.process (run : Generated I W P) (hb : 0 < b) (x y : V)
    (priority : W.key (W.owner x) ≤ W.key (W.owner y)) :
    ∃ J, Generated I W J ∧ P ≤ J ∧ Ready I J x y := by
  by_cases ok : Ready I P x y
  · exact ⟨P,run,le_rfl,ok⟩
  unfold Ready at ok
  push Not at ok
  obtain ⟨fx,fy,n,d,viol⟩ := ok
  obtain ⟨t,av⟩ := choose_track I hb fx fy d
  refine ⟨_,run.buy t fx fy priority av viol,t.buy_mono _,?_⟩
  intro _ _ m h
  have eq : n = m := by exact_mod_cast d.symm.trans h
  exact (t.fixed P).weaken (by omega)

theorem generated_completion (I : Initial G H a b D E K F Q₀ Z) (W : OrderPlan I)
    (hb : 0 < b) (pairs : Finset (V × V)) :
    ∃ P, Generated I W P ∧ ∀ p ∈ pairs, Ready I P p.1 p.2 := by
  classical
  induction pairs using Finset.induction_on with
  | empty => exact ⟨_,.empty,by simp⟩
  | @insert p pairs _ ih =>
    obtain ⟨P,run,doneP⟩ := ih
    have next : ∃ J, Generated I W J ∧ P ≤ J ∧ Ready I J p.1 p.2 := by
      rcases le_total (W.key (W.owner p.1)) (W.key (W.owner p.2)) with h|h
      · exact run.process hb _ _ h
      obtain ⟨J,new,le,ok⟩ := run.process hb _ _ h
      exact ⟨J,new,le,ok.flip⟩
    obtain ⟨J,new,le,ok⟩ := next
    refine ⟨J,new,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|old
    · exact ok
    exact fun fx fy n d => (doneP q old fx fy n d).mono le
end Better.Balls
