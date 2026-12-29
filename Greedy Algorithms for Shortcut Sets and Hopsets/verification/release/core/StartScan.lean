import Sweep
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

def resetLabels := (doFor 4 4 nodes fun a => store 8 a ShortcutRAM.inf) >>ₛ store 8 0 nodes
def runScans := doFor 4 4 (nodes-1) fun _ => sweep
def search := resetLabels >>ₛ runScans

theorem initial_scan (hn : 8 ≤ c.n) (b : DataOK f m) :
    Good f (act c resetLabels m) ∧ D c (act c resetLabels m) .source = dim c := by
  have h := space c
  have lim := large hn
  let z := act c (doFor 4 4 nodes fun a => store 8 a ShortcutRAM.inf) m
  have all : ∀ x, loc x < dim c → D c z x = 4*dim c := by
    apply dim_loop 4 (fun a => store 8 a ShortcutRAM.inf)
      (fun i t => ∀ x, loc x < i → D c t x = 4*dim c) (by simp)
    intro i hi t prev x hx
    have low : i ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by omega
    have reg := reg_of (i:=4) (s:=setReg c t 4 i) h (by decide) (set_get h (by decide) low) (h.fits low)
    rw [D,store_act,reg,inf_eval hn,read_write,h.fits low,h.fits (x:=4*dim c) (by omega)]
    split
    · rfl
    rename_i no
    exact (read_other (by decide : 0%256≠8%256)).trans (prev x (by omega))
  let t := act c resetLabels m
  have labs (x : Node c) : D c t x = if x=.source then dim c else 4*dim c := by
    have eq : t = wr c z 8 0 (dim c) := by
      unfold t resetLabels;rw [seq_act,store_act,dim_eval];rfl
    rw [eq,D,read_write,h.fits (x:=0) (by omega),h.fits (x:=dim c) (by omega)]
    split
    · rename_i l
      have e := loc_inj (show loc x = loc (.source : Node c) from l.2.symm)
      rw [ite_eq_left e]
    rename_i l
    rw [ite_eq_right (show x≠.source by rintro rfl;exact l ⟨rfl,rfl⟩)]
    exact all x (loc_lt x)
  have fin (x : Node c) (hx : D c t x < 4*dim c) : x=.source := by
    by_contra ne;rw [labs,ite_eq_right ne] at hx;omega
  have b' : DataOK f t := by
    refine ⟨fun x y => (frame c resetLabels m (by decide) _).trans (b.caps x y),
      fun x y => (frame c resetLabels m (by decide) _).trans (b.gains x y),?_⟩
    rw [← b.val];funext x y;exact frame c resetLabels m (by decide) _
  refine ⟨⟨b',fun x => ?_,fun x hx => ?_,⟨fun _ => 0,fun y e hy => (e (fin y hy)).elim⟩⟩,?_⟩
  · rw [labs];split <;> omega
  · have := fin x hx;subst x
    exact ⟨.nil,allowed_nil _ _,by rw [labs,ite_eq_left rfl,weight,add_zero]⟩
  rw [labs,ite_eq_left rfl]

theorem sweep_run (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (opt : f.IsMinCost) (g : Good f m) (start : D c m .source = dim c) :
    Good f (act c runScans m) ∧
    ∃ d, Sweeps f.residual (W c) (dim c) .source d ∧ d (dim c-1) = D c (act c runScans m) := by
  let s := fun j => (times c 4 (sweep.run c) m j).1
  have one (j : ℕ) (hj : Good f (s j)) : Scan f (s j) (s (j+1)) f.residual := by
    have base : Scan f (s j) (s j) (fun _ _ => False) := ⟨hj,fun _ => le_rfl,by simp⟩
    have a := base.reg 4 j
    exact a.join (scan_all ok hn ac hk opt a.good) (fun _ _ e => .inr e)
  have good (j : ℕ) : Good f (s j) := by
    induction j with
    | zero => exact g
    | succ j ih => exact (one j ih).good
  have n : (nodes-1).eval c m = dim c-1 := by
    rw [evalsub,dim_eval,show (1:E).eval c m = 1 from rfl]
    exact (space c).fits (by unfold dim;omega)
  have eq : act c runScans m = s (dim c-1) := by
    simp only [runScans,doFor,act,Cmd.run,n,Nat.min_eq_right (show dim c-1 ≤ 4*(c.n+1) by unfold dim;omega)]
    rfl
  rw [eq]
  exact ⟨good _,fun j => D c (s j),⟨card_dim c,start,fun j _ => (one j (good j)).lower,
    fun j _ => (one j (good j)).done,(good _).path⟩,rfl⟩
end ShortcutRAM.Dense
