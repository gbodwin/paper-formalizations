import Extraction
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m t : Mem} {i j k u : Nat}

theorem stepTimes (c : Config) (f : Cmd) (m : Mem) (j : Nat) :
    (times c 4 (f.run c) m (j+1)).1 = act c f (setReg c (times c 4 (f.run c) m j).1 4 j) := rfl

theorem log_chain (h : Room c) (R : RangeOK c) (hi : i < slots c) (ei : register m 3 = i)
    (p : Log c k m) : Log c (k+4*(c.n+1)) (act c (extract (r 3)) m) := by
  change Log c _ (act c (put 7 0 >>ₛ doFor 4 4 nodes (fun _ => pick (r 3))) m)
  rw [seq_act]
  let y := act c (put 7 0) m
  have py : Log c k y := p.frame (sameRun c _ _ (by intro b hb; rcases hb with rfl|rfl|rfl <;> decide))
  have e : register y 3 = i := (reg_fixed h _ _ (by decide)).trans ei
  let f := pick (r 3)
  have inv (a : Nat) :
      Log c (k+a) (times c 4 (f.run c) y a).1 ∧ register (times c 4 (f.run c) y a).1 3 = i := by
    induction a with
    | zero => exact ⟨py,e⟩
    | succ a ih =>
      let z := setReg c (times c 4 (f.run c) y a).1 4 a
      have ez : register z 3 = i := (get_other h (by decide) (by decide)).trans ih.2
      rw [stepTimes,Nat.add_succ]
      exact ⟨log_pick h R hi ez (ih.1.frame (sameReg _ _ _ _)),
        (reg_fixed h f z (by decide)).trans ez⟩
  let n := min (4*(c.n+1)) (nodes.eval c y)
  simp only [doFor,act,Cmd.run]
  exact (inv n).1.slack (Nat.add_le_add_left (Nat.min_le_left _ _) _)

def setup := prepare >>ₛ splitNetwork >>ₛ (doFor 3 1 width fun _ => augment)
def tailProg := fourHop >>ₛ entries >>ₛ put 8 1 >>ₛ put 15 0

theorem start_split (c : Config) :
    start c = act c tailProg (act c (doFor 3 1 width extract) (act c setup (raw c))) := by
  simp only [start,tailProg,cover,setup,raw,seq_act]

theorem log_all (h : Room c) (R : RangeOK c) : Log c (slots c*(4*(c.n+1))) (start c) := by
  let y := act c setup (raw c)
  have p : Log c 0 y := by
    apply Log.empty
    intro b hb j
    unfold y
    rw [frame _ _ _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel)]
    suffices ∀ k, rd (load c k).1 b j = 0 from this _
    intro k
    induction k with
    | zero => simp [load,rd]
    | succ k ih =>
      simp only [load]; split
      · exact ih
      exact (read_other (by rcases hb with rfl|rfl|rfl <;> decide : 1%256 ≠ b%256)).trans ih
  have e : register y 1 = slots c := by
    unfold slots
    rw [start_split,reg_fixed h tailProg _ (by decide +kernel),reg_fixed h (doFor 3 1 width extract) _ (by decide +kernel)]
  have w : width.eval c y = slots c :=
    (reg_eval h (by decide) (by rw [e]; have := R.width;omega)).trans e
  rw [start_split]
  apply Log.frame _ (sameRun c tailProg _ (by intro b hb; rcases hb with rfl|rfl|rfl <;> decide +kernel))
  apply bounded_loop c 3 _ w R.width extract (fun i m => Log c (i*(4*(c.n+1))) m)
  · simpa using p
  intro i hi s prev
  rw [Nat.succ_mul]
  exact log_chain (m:=setReg c s 3 i) h R hi (set_small h (Nat.lt_of_lt_of_le hi R.width) _ (by decide))
    (prev.frame (sameReg _ _ _ _))
end ShortcutRAM.Pre
