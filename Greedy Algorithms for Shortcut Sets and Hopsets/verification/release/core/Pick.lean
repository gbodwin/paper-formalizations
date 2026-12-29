import Consume
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd Cache
variable {c : Config} {m t u : Mem} {x y : Node c} {d : ℕ}

theorem nextSame (s : sameLists m t) (d : ℕ) (y : Node c) :
    sameLists (nextRow c m d y) (nextRow c t d y) := by
  unfold nextRow
  split
  · exact s
  intro b hb j
  simp only [appendItem,read_write,s 11 (by decide),s b hb]

theorem reward_frame (c : Config) (m : Mem) (p : Cmd) (safe : avoids 6 p = true)
    (h : reward_ok c m) : reward_ok c (act c p m) := by
  intro x y
  rw [frame _ _ _ safe]
  exact h x y

def afterStep (c : Config) (m t : Mem) (x y : Node c) (d : ℕ) :=
  amount c m x y ≠ 0 ∧ register t 7 = loc y ∧ sameLists (nextRow c m d y) t ∧
    ∀ a b, amount c t a b = if x=a ∧ y=b then amount c m a b-1 else amount c m a b

theorem move_one (hn : 8 ≤ c.n) (hd : d < c.n) (ed : register m 3 = d)
    (e7 : register m 7 = loc x) (ne : x ≠ .sink) (re : reward_ok c m)
    (pos : ∃ y, amount c m x y ≠ 0)
    (legal : ∀ y, amount c m x y ≠ 0 → ChainCoverFlow.edge (graph c) x y) :
    ∃ y, afterStep c m (act c (Pre.pick (r 3)) m) x y d := by
  have h := space c
  let t := act c chooseLast m
  have candidate := chosen_last hn x e7
  obtain ⟨y,ny,ey⟩ : ∃ y, amount c m x y ≠ 0 ∧ register t 8 = loc y := by
    rcases candidate with ⟨a,_⟩|⟨y,_,nz,e,_⟩
    · obtain ⟨v,hv⟩ := pos
      exact (hv (a v (loc_lt v))).elim
    exact ⟨y,nz,e⟩
  have go : ((r 7 =ₛ 1) =ₛ 0).eval c m ≠ 0 := by
    have z : loc x ≠ 1 := fun e => ne (loc_inj (show loc x = loc (.sink : Node c) from e))
    change word c (if word c (if (r 7).eval c m = word c 1 then 1 else 0) = word c 0 then 1 else 0) ≠ 0
    simp [reg_of h (by decide) e7 (h.fits (loc_fits c x)),h.fits (x:=1) (by omega),
      h.fits (x:=0) (by omega),z]
  let u := act c (push (r 3)) t
  have tx : register t 7 = loc x := (reg_fixed h chooseLast _ (by decide)).trans e7
  have td : register t 3 = d := (reg_fixed h chooseLast _ (by decide)).trans ed
  have ux : register u 7 = loc x := (reg_fixed h _ _ (by decide)).trans tx
  have uy : register u 8 = loc y := (reg_fixed h _ _ (by decide)).trans ey
  have same := log_reward hn tx ey hd td (reward_frame c m chooseLast (by decide) re) (legal y ny)
  have before := nextSame (sameRun c chooseLast m (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide)) d y
  have last := sameRun c consume u (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide)
  have left := take_amount hn ux uy
  have eq : act c (Pre.pick (r 3)) m = act c consume u := by
    rw [Pre.pick,guard_act,ite_eq_right go]
    simp only [u,t,chooseLast,push,seq_act]
  rw [eq]
  refine ⟨y,ny,left.1,fun b hb j => (last b hb j).trans
    ((same b hb j).trans (before b hb j)),fun a b => ?_⟩
  rw [left.2,amount,show u = act c (push (r 3)) (act c chooseLast m) by rfl,
    frame _ _ _ (by decide),frame _ _ _ (by decide)]
  rfl

theorem sink_skip (e7 : register m 7 = 1) (c : Config) :
    act c (Pre.pick (r 3)) m = m := by
  have h := space c
  have z : ((r 7 =ₛ 1) =ₛ 0).eval c m = 0 := by
    change word c (if word c (if (r 7).eval c m = word c 1 then 1 else 0) = word c 0 then 1 else 0) = 0
    simp [reg_of h (by decide) e7 (h.fits (x:=1) (by omega)),h.fits (x:=1) (by omega),
      h.fits (x:=0) (by omega)]
  rw [Pre.pick,guard_act,ite_eq_left z]
end ShortcutRAM.Dense
