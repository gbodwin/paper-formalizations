import Rewind
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

def Certified (c : Config) (k i : ℕ) (m : Mem) :=
  ∃ f : Flow (graph c) k i, DataOK f m ∧ f.IsMinCost ∧
    (0 < i → f.PriceCertificate (fun x => D c m x))

theorem next_flow {s : Node c → ℕ} (tree : Tree f m s) (b : Back f m t s .source) :
    Certified c k (i+1) t := by
  have bal (j : Node c) : (∑ a, A c t j a) + (if j=.sink then i+1 else 0) =
      (∑ a, A c t a j) + (if j=.source then i+1 else 0) := by
    rw [b.bal j];by_cases e : j=.source <;> simp [e,add_assoc]
  let g : Flow (graph c) k (i+1) := ⟨A c t,b.bound,bal⟩
  have cert : g.PriceCertificate (fun x => D c t x) := by
    have d : D c t = D c m := funext fun j => b.same 8 (by decide) _
    rw [d]
    intro a z
    by_cases e : A c t a z = f.amount a z
    · change g.amount a z = _ at e
      rw [e];exact tree.price a z
    have zero := (b.changed _ _ e).2.2
    exact ⟨fun _ => zero.ge,fun _ => zero.le⟩
  exact ⟨g,⟨fun a z => (b.same 5 (by decide) _).trans (tree.caps a z),
    fun a z => (b.same 6 (by decide) _).trans (tree.gains a z),rfl⟩,
    g.minCost_of_prices _ cert,fun _ => cert⟩

def realRetreat := guard (r 7) (put 8 (atWord 9 (r 7)) >>ₛ addArc >>ₛ subArc >>ₛ put 7 (r 8))

theorem same_loop (c : Config) (m : Mem) (a b : Cmd) (step : ∀ t, act c a t = act c b t) :
    act c (doFor 4 4 nodes (fun _ => a)) m =
    act c (doFor 4 4 nodes (fun _ => b)) m := by
  suffices ∀ j, (times c 4 (a.run c) m j).1 = (times c 4 (b.run c) m j).1 from
    this (min (4*(c.n+1)) (nodes.eval c m))
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [stepTimes,stepTimes,ih,step]

theorem real_loop (c : Config) (m : Mem) :
    act c (doFor 4 4 nodes (fun _ => realRetreat)) m =
    act c (doFor 4 4 nodes (fun _ => retreat)) m := by
  have step (t : Mem) : act c realRetreat t = act c retreat t := by
    simp only [realRetreat,retreat,edits,guard_act,seq_act]
  exact same_loop c m _ _ step

theorem one_pass (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (hk : k ≤ c.n) (hi : i < k) (prev : Certified c k i m) :
    Certified c k (i+1) (act c ShortcutRAM.augment (setReg c m 3 i)) := by
  obtain ⟨f,data,opt,_⟩ := prev
  obtain ⟨s,tree⟩ := found ok hn ac hk hi opt (data.reg 3 i)
  have eq (t : Mem) : act c ShortcutRAM.augment t = act c rewind (act c search t) := by
    change act c ((doFor 4 4 nodes fun a => store 8 a ShortcutRAM.inf) >>ₛ store 8 0 nodes >>ₛ runScans >>ₛ put 7 1 >>ₛ doFor 4 4 nodes (fun _ => realRetreat)) t = _
    simp only [rewind,search,resetLabels,seq_act,real_loop]
  rw [eq]
  exact next_flow tree (back_all hn hk ac tree)

theorem base_flow (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (w : slots c = k) : Certified c k 0 (net c) := by
  let f : Flow (graph c) k 0 := ⟨fun _ _ => 0,fun _ _ => Nat.zero_le _,fun _ => by simp⟩
  refine ⟨f,⟨fun a z => ?_,fun a z => (stable c 6 (by decide) _).symm,?_⟩,?_,by simp⟩
  · rw [← w,← cap_exact ok hn,capAt,stable _ _ (by decide)]
  · funext a z;exact clear_amount c _
  intro g
  simp only [Flow.totalCost,g.zero_flow_amount ac,f,le_refl]

theorem all_passes (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (w : slots c = k) : Certified c k k (solved c) := by
  have h := space c
  have hk : k ≤ c.n := w ▸ (width_bound ok hn).2
  have reg : register (net c) 1 = k :=
    (reg_fixed h splitNetwork _ (by decide)).trans ((correct_input ok).width.trans w)
  have len : width.eval c (net c) = k := reg_of h (by decide) reg (h.fits (by omega))
  have eq : solved c = act c (doFor 3 1 width (fun _ => ShortcutRAM.augment)) (net c) := by
    simp only [solved,setup,net,beforeNet,seq_act]
  rw [eq]
  exact bounded_loop c 3 width len hk (fun _ => ShortcutRAM.augment) (Certified c k)
    (base_flow ok hn ac w) (fun _ hi _ p => one_pass ok hn ac hk hi p)

theorem flow_checks (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c))
    (w : slots c = k) : Feasible c k ∧ Reduced c (amtAt c) := by
  obtain ⟨f,h,_,price⟩ := all_passes ok hn ac w
  have val : amtAt c = f.amount := h.val
  refine ⟨⟨w,fun x y => ?_,by rw [val];exact f.balance⟩,fun x y => ?_⟩
  · rw [val,cap_exact ok hn,w];exact f.bounded x y
  have p := price (w ▸ (width_bound ok hn).1) x y
  simp only [Flow.reducedCost,cost_exact ok hn] at p
  rw [val,cap_exact ok hn,w]
  change (_ → D c (solved c) y + gainAt c x y ≤ D c (solved c) x) ∧
    (_ → D c (solved c) x ≤ D c (solved c) y + gainAt c x y)
  constructor
  · intro e;have := p.1 e;omega
  intro e;have := p.2 e;omega
end ShortcutRAM.Dense
