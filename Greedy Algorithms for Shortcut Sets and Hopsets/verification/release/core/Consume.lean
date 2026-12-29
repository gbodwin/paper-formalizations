import ChooseLast
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd Cache
variable {c : Config} {m : Mem} {x y : Node c} {d : ℕ}
theorem take_amount (hn : 8 ≤ c.n) (e7 : register m 7 = loc x) (e8 : register m 8 = loc y) :
    let z := act c consume m
    register z 7 = loc y ∧ ∀ a b : Node c,
      amount c z a b = if x=a ∧ y=b then amount c m a b-1 else amount c m a b := by
  have h := space c
  have a := reg_of h (by decide) e7 (h.fits (loc_fits c x))
  have b := reg_of h (by decide) e8 (h.fits (loc_fits c y))
  have ad := arc_eval (x:=x) (y:=y) hn a b
  have one : (1:E).eval c m = 1 := h.fits (x:=1) (by omega)
  have low : amount c m x y < c.modulus := by
    unfold amount;rw [word_eq];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have val : (amt (r 7) (r 8) - 1).eval c m = amount c m x y - 1 := by
    rw [evalsub,amt,E.eval,ad,one]
    change word c (amount c m x y-1) = _
    rw [word_eq,Nat.mod_eq_of_lt (by omega)]
  let z := wr c m 7 (addr c x y) (amount c m x y-1)
  have e8' : register z 8 = loc y := (read_other (by decide : 7%256 ≠ 0%256)).trans e8
  dsimp only
  rw [consume,seq_act,store_act,ad,val,put_act h (by decide),
    reg_of h (by decide) e8' (h.fits (loc_fits c y))]
  refine ⟨set_get h (by decide) (loc_fits c y),fun i j => ?_⟩
  change word c (rd (setReg c z 7 (loc y)) 7 (addr c i j)) = _
  unfold setReg z
  rw [read_other (by decide : 0%256 ≠ 7%256),read_write,address_ok c hn]
  simp only [addr_inj,true_and]
  split
  · rename_i eq;obtain ⟨rfl,rfl⟩ := eq
    rw [ww,word_eq,Nat.mod_eq_of_lt (by omega)]
  · rfl

def reward_ok (c : Config) (m : Mem) :=
  ∀ x y : Node c, word c (rd m 6 (addr c x y)) ≠ 0 ↔ markInput x y

theorem reward_start (ok : Valid c) (hn : 8 ≤ c.n) : reward_ok c (solved c) := by
  intro x y
  have h := space c
  rw [stable _ _ (by decide),net_exact ok hn _ (by decide)]
  classical
  by_cases e : markInput x y
  · simp [target,e,h.fits (x:=1) (by omega)]
  simp [target,e,h.fits (x:=0) (by omega)]

def push (x : E) := guard (reward (r 7) (r 8)) (put 9 ((r 7-2)/4) >>ₛ record x)
def nextRow (c : Config) (m : Mem) (d : ℕ) (y : Node c) :=
  match y.asMark with
  | none => m
  | some v => appendItem c m d v.val

theorem log_reward (hn : 8 ≤ c.n) (e7 : register m 7 = loc x) (e8 : register m 8 = loc y)
    (hd : d < c.n) (ed : register m 3 = d) (re : reward_ok c m)
    (leg : ChainCoverFlow.edge (graph c) x y) :
    sameLists (nextRow c m d y) (act c (push (r 3)) m) := by
  have h := space c
  have a := reg_of h (by decide) e7 (h.fits (loc_fits c x))
  have b := reg_of h (by decide) e8 (h.fits (loc_fits c y))
  have ad := arc_eval (x:=x) (y:=y) hn a b
  rw [push,guard_act,reward,E.eval,ad]
  cases eq : y.asMark with
  | none =>
    have z : word c (rd m 6 (addr c x y)) = 0 := by
      by_contra bad
      obtain ⟨v,_,rfl⟩ := (re x y).mp bad
      contradiction
    rw [ite_eq_left z,nextRow,eq]
    exact fun _ _ _ => rfl
  | some v =>
    have he := Vertex.asMark_eq_some.mp eq
    have hx := (edge_into_mark (graph c) x v).mp (he ▸ leg)
    have nz := (re x y).mpr ⟨v,hx,he⟩
    rw [ite_eq_right nz,nextRow,eq,seq_act]
    let z := act c (put 9 ((r 7-2)/4)) m
    have e3 : register z 3 = d := (reg_fixed h _ _ (by decide)).trans ed
    have val : ((r 7-2)/4).eval c m = v.val := by
      change word c ((r 7-2).eval c m / word c 4) = _
      rw [evalsub,a,hx,show (2:E).eval c m=2 from h.fits (x:=2) (by omega)]
      have := v.isLt
      simp only [loc,Vertex.entry,zone,Nat.add_zero,Nat.add_sub_cancel,
        h.fits (x:=4*v.val) (by omega),h.fits (x:=4) (by omega),Nat.mul_div_cancel_left _ (by decide : 0<4)]
      exact h.fits (by omega)
    have e9 : register z 9 = v.val := by
      unfold z;rw [put_act h (by decide),val];exact set_small h v.isLt _ (by decide)
    rw [record_eq h hd e3,small h v.isLt (by decide) e9]
    have eqz : sameLists m z := sameRun _ _ _ (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide)
    intro b hb j
    simp only [appendItem,read_write,eqz 11 (by decide),eqz b hb]
end ShortcutRAM.Dense
