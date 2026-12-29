import Stamp
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

abbrev Tests (c : Config) := Node c → Node c → Prop
structure Scan (f : Flow (graph c) k i) (m t : Mem) (P : Tests c) : Prop where
  good : Good f t
  lower : ∀ j, D c t j ≤ D c m j
  done : ∀ a b, P a b → D c m a < 4*dim c → (D c t b : ℤ) ≤ D c m a + W c a b

variable {P Q T : Tests c}
theorem Scan.join (a : Scan f m t P) (b : Scan f t u Q)
    (sub : ∀ x y, T x y → P x y ∨ Q x y) : Scan f m u T := by
  refine ⟨b.good,fun j => (b.lower j).trans (a.lower j),fun x y e h => ?_⟩
  rcases sub x y e with p|q
  · have := a.done x y p h
    have := b.lower y;omega
  have := b.done x y q ((a.lower x).trans_lt h)
  have := a.lower x;omega

theorem DataOK.reg (g : DataOK f m) (r v : ℕ) : DataOK f (setReg c m r v) := by
  refine ⟨fun a b => (read_other (by decide : 0%256≠5%256)).trans (g.caps a b),
    fun a b => (read_other (by decide : 0%256≠6%256)).trans (g.gains a b),?_⟩
  rw [← g.val];funext a b;exact read_other (by decide : 0%256≠7%256)

theorem Scan.reg (a : Scan f m t P) (r v : ℕ) : Scan f m (setReg c t r v) P := by
  have hd : D c (setReg c t r v) = D c t := funext fun _ => read_other (by decide : 0%256≠8%256)
  have hp : predAt c (setReg c t r v) = predAt c t := funext fun _ => read_other (by decide : 0%256≠9%256)
  refine ⟨⟨a.good.toDataOK.reg r v,?_,?_,?_⟩,?_,?_⟩ <;> rw [hd]
  · exact a.good.bound
  · exact a.good.path
  · rw [hp];exact a.good.stamps
  · exact a.lower
  exact a.done

theorem large (hn : 8 ≤ c.n) :
    4*dim c+1 ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by unfold dim;nlinarith [Nat.mul_le_mul_left c.n hn,Nat.zero_le (4*c.n*c.n*c.n)]

theorem inf_eval (hn : 8 ≤ c.n) (m : Mem) : ShortcutRAM.inf.eval c m = 4*dim c := by
  have := large hn
  rw [ShortcutRAM.inf,evalmul,dim_eval,show (4:E).eval c m = 4 from rfl]
  exact (space c).fits (by omega)

theorem Good.label (g : Good f m) (hn : 8 ≤ c.n) {a : E} (e : a.eval c m = loc x) :
    (dist a).eval c m = D c m x := by
  rw [dist,E.eval,e];exact (space c).fits ((g.bound x).trans (by have := large hn;omega))

theorem test_lt (c : Config) (m : Mem) (a b : E) :
    (a <ₛ b).eval c m = if a.eval c m < b.eval c m then 1 else 0 := by
  change word c (if _ then 1 else 0) = _
  split <;> rfl

theorem improve (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (g : Good f m)
    {a b z : E} (ea : a.eval c m = loc x) (eb : b.eval c m = loc y)
    (sta : a.eval c (wr c m 8 (loc y) (z.eval c m)) = loc x)
    (stb : b.eval c (wr c m 8 (loc y) (z.eval c m)) = loc y)
    (e : f.residual x y) (ez : (z.eval c m : ℤ) = D c m x + W c x y) :
    Scan f m (act c (relax a b z) m) (fun j l => j=x ∧ l=y) := by
  have sx := g.label hn ea
  have sy := g.label hn eb
  rw [relax,guard_act,evalmul,test_lt,test_lt,sx,sy,inf_eval hn]
  by_cases h : D c m x < 4*dim c ∧ z.eval c m < D c m y
  · rw [ite_eq_left h.1,ite_eq_left h.2,ite_eq_right (show word c (1*1) ≠ 0 from Nat.one_ne_zero),
      seq_act,store_act,store_act,eb,sta,stb]
    let t := wr c (wr c m 8 (loc y) (z.eval c m)) 9 (loc y) (loc x)
    have eqd (j : Node c) : D c t j = if j=y then z.eval c m else D c m j := by
      unfold D t
      rw [read_other (by decide : 9%256≠8%256),read_write,(space c).fits (loc_fits c y),
        word_eq,Nat.mod_eq_of_lt (eval_fits c m z)];simp only [loc_inj.eq_iff,eq_comm (a:=y),true_and]
    have eqp (j : Node c) : predAt c t j = if j=y then loc x else predAt c m j := by
      unfold predAt t
      rw [read_write,(space c).fits (loc_fits c y),(space c).fits (loc_fits c x),
        read_other (by decide : 8%256≠9%256)];simp only [loc_inj.eq_iff,eq_comm (a:=y),true_and]
    have data : DataOK f t := by
      have same (r : ℕ) (hr : r=5 ∨ r=6 ∨ r=7) (j : ℕ) : rd t r j = rd m r j := by
        unfold t
        rcases hr with rfl|rfl|rfl <;> rw [read_other (by decide),read_other (by decide)]
      refine ⟨fun a b => (same 5 (by decide) _).trans (g.caps a b),
        fun a b => (same 6 (by decide) _).trans (g.gains a b),?_⟩
      rw [← g.val];funext a b;exact same 7 (by decide) _
    refine ⟨g.drop ac e h.1 ez h.2 data eqd eqp,fun j => ?_,?_⟩
    · rw [eqd];split
      · rename_i q;subst j;exact h.2.le
      exact le_rfl
    rintro _ _ ⟨rfl,rfl⟩ _
    rw [eqd,ite_eq_left rfl];exact ez.le
  have zero : (if D c m x < 4*dim c then 1 else 0)*(if z.eval c m < D c m y then 1 else 0)=0 := by
    split <;> split <;> first | rfl | contradiction | omega
  rw [zero,ite_eq_left (show word c 0 = 0 from rfl)]
  refine ⟨g,fun _ => le_rfl,?_⟩
  rintro _ _ ⟨rfl,rfl⟩ _;omega
end ShortcutRAM.Dense
