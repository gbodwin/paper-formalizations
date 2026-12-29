import WalkAmount
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow DirectedPaths Pre CanonicalSegments SimpleGraph Cache
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m t u : Mem} {d i k r : ℕ}
variable {f : Flow (graph c) k (r+1)} {x y : Node c} {p : DWalk (.source : Node c) x}

theorem stored_more (ac : Acyclic (graph c)) (hd : d < c.n)
    (adj : (⊤ : SimpleGraph (Node c)).Adj x y)
    (hp : Allowed (ChainCoverFlow.edge (graph c)) (more p adj))
    (w : Stored c t d (trace p)) (a : Keeps c m t d) (st : sameLists (nextRow c t d y) u) :
    Stored c u d (trace (more p adj)) ∧ Keeps c m u d := by
  have hb := trace_bound ac hp
  have eq : trace (more p adj) = trace p ++ (y.asMark).toList := by
    rw [trace,more,Walk.support_append,List.filterMap_append]
    cases he : y.asMark <;> simp [trace,he]
  rw [eq] at hb ⊢
  unfold nextRow at st
  cases e : y.asMark with
  | none =>
    rw [e] at st
    simpa using And.intro (w.frame st) (a.frame st)
  | some v =>
    rw [e] at st
    simp only [e,Option.toList_some,List.length_append,List.length_cons,List.length_nil] at hb
    exact ⟨(w.snoc hd hb v).frame st,(a.snoc w hd hb v).frame st⟩

structure StepState (f : Flow (graph c) k (r+1)) (m t : Mem) (d i : ℕ)
    {x : Node c} (p : DWalk (.source : Node c) x) : Prop where
  here : register t 7 = loc x
  chain : register t 3 = d
  reward : reward_ok c t
  live : x = .sink ∨ p.length = i
  path : Allowed (ChainCoverFlow.edge (graph c)) p
  used : Used f t p
  tape : Stored c t d (trace p)
  rest : Keeps c m t d

theorem StepState.advance (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hd : d < c.n)
    (s : StepState f m t d i p) :
    ∃ y, ∃ q : DWalk (.source : Node c) y,
      StepState f m (act c (Pre.pick (ShortcutRAM.r 3)) (setReg c t 4 i)) d (i+1) q := by
  let z := setReg c t 4 i
  have h := space c
  have here : register z 7 = loc x := (get_other h (by decide) (by decide)).trans s.here
  have chain : register z 3 = d := (get_other h (by decide) (by decide)).trans s.chain
  have re : reward_ok c z := by
    intro a b
    unfold z setReg;rw [read_other (by decide : 0%256 ≠ 6%256)]
    exact s.reward a b
  have used : Used f z p := by
    intro a b
    unfold amount z setReg
    rw [read_other (by decide : 0%256 ≠ 7%256)]
    exact s.used a b
  have tape : Stored c z d (trace p) := s.tape.frame (sameReg _ _ _ _)
  have rest : Keeps c m z d := s.rest.frame (sameReg _ _ _ _)
  by_cases eq : x = .sink
  · subst x
    rw [sink_skip here]
    exact ⟨_,p,here,chain,re,Or.inl rfl,s.path,used,tape,rest⟩
  obtain ⟨y,step⟩ := move_one hn hd chain here eq re (can_advance used eq)
    (fun _ => backward_step used)
  have e := backward_step used step.1
  have ne : x ≠ y := fun he => (ne_of_lt (rank_lt_of_edge ac e)) (congrArg _ he)
  have adj : (⊤ : SimpleGraph (Node c)).Adj x y := by simpa using ne
  have path := more_allowed s.path adj e
  obtain ⟨written,kept⟩ := stored_more ac hd adj path tape rest step.2.2.1
  exact ⟨y,more p adj,step.2.1,(reg_fixed h _ _ (by decide)).trans chain,
    reward_frame c z _ (by decide) re,Or.inr (by simp [more,s.live.resolve_left eq]),
    path,used_more used adj step,written,kept⟩

theorem unit_loop (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hd : d < c.n)
    (e3 : register m 3 = d) (re : reward_ok c m) (empty : Stored c m d [])
    (am : ∀ a b, amount c m a b = f.amount a b) :
    let t := act c (extract (ShortcutRAM.r 3)) m
    ∃ q : UnitPath (Fin c.n), StepState f m t d (dim c) q := by
  let I (i : ℕ) (t : Mem) := ∃ x, ∃ p : DWalk (.source : Node c) x, StepState f m t d i p
  suffices I (dim c) (act c (extract (ShortcutRAM.r 3)) m) by
    obtain ⟨x,p,s⟩ := this
    have eq : x = .sink := by
      have lt := (ChainDistance.Context.allowed_isPath (split_acyclic ac) p s.path).length_lt
      rw [vertex_count,Fintype.card_fin] at lt
      exact s.live.resolve_right (ne_of_lt lt)
    subst x
    exact ⟨p,s⟩
  change I _ (act c (put 7 0 >>ₛ doFor 4 4 nodes (fun _ => Pre.pick (ShortcutRAM.r 3))) m)
  rw [seq_act]
  apply dim_loop 4 (fun _ => Pre.pick (ShortcutRAM.r 3)) I
  · have h := space c
    have same := sameRun c (put 7 0) m (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide)
    refine ⟨.source,.nil,?_,(reg_fixed h _ _ (by decide)).trans e3,
      reward_frame c m _ (by decide) re,Or.inr rfl,allowed_nil _ _,?_,empty.frame same,
      fun _ _ _ _ _ hw => hw.frame same⟩
    · rw [put_act h (by decide),show (0:E).eval c m=0 from h.fits (x:=0) (by omega)]
      exact set_get h (by decide) (by omega : 0 ≤ _+4*c.n*c.n*c.n)
    · intro a b
      rw [amount,frame _ _ _ (by decide),ChainCoverFlow.traverse,add_zero]
      exact am a b
  · rintro i _ t ⟨x,p,s⟩
    exact s.advance hn ac hd
end ShortcutRAM.Dense
