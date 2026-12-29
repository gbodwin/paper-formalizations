import Seed
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m : Mem} {i j k u v : Nat}

def sweepRow (x y : E) := each 5 fun z => guard (reach x z) (store 2 (ix y z) 1)
def update (x y : E) := guard (reach y x) (sweepRow x y)
def close := each 3 fun x => each 4 (update x)

def Partial (c : Config) (k i j : Nat) (s : Mem) :=
  ∀ a < c.n, ∀ b < c.n, mark c s a b ↔
    W c k a b ∨ (a < i ∨ a = i ∧ b < j) ∧ W c k a k ∧ W c k k b

theorem Partial.reg (p : Partial c k i j m) (d x : Nat) :
    Partial c k i j (setReg c m d x) :=
  fun _ ha _ hb => (mark_reg _ _ _ _ _ _).trans (p _ ha _ hb)

theorem test {a b : E} (h : Room c) (hu : u < c.n) (hv : v < c.n)
    (ea : a.eval c m = u) (eb : b.eval c m = v) :
    (reach a b).eval c m ≠ 0 ↔ mark c m u v := by
  unfold reach mark; rw [E.eval,eval_index h hu hv ea eb]

theorem cell_step (h : Room c) (hk : k < c.n) (hi : i < c.n) (hj : j < c.n)
    (ik : W c k i k) (p : Partial c k i j m)
    (e3 : register m 3 = k) (e4 : register m 4 = i) (e5 : register m 5 = j) :
    Partial c k i (j+1) (act c (guard (reach (r 3) (r 5)) (store 2 (ix (r 4) (r 5)) 1)) m) := by
  have ek := small h hk (by decide) e3
  have ei := small h hi (by decide) e4
  have ej := small h hj (by decide) e5
  have iff := (test h hk hj ek ej).trans (p _ hk _ hj)
  intro a ha b hb
  have old := p a ha b hb
  rw [guard_act]
  split
  · rename_i zero
    have absent : ¬W c k k j := fun x => iff.mpr (.inl x) zero
    rw [old]
    by_cases eq : b = j
    · subst b; simp [absent]
    have : (b < j+1) ↔ b < j := by omega
    rw [this]
  · rename_i nz
    have kj := (iff.mp nz).elim id (fun x => x.2.2)
    rw [store_act,eval_index h hi hj ei ej]
    unfold mark
    rw [read_write,h.fits (addr_le hi hj)]
    by_cases eq : i*c.n+j = a*c.n+b
    · obtain ⟨rfl,rfl⟩ := (distinct hj hb).mp eq
      rw [ite_eq_left ⟨rfl,rfl⟩]
      exact iff_of_true (by change word c (word c (word c 1)) ≠ 0; simp [h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]) (.inr ⟨.inr ⟨rfl,Nat.lt_succ_self _⟩,ik,kj⟩)
    · rw [ite_eq_right (fun h => eq h.2)]
      rw [distinct hj hb] at eq
      have he : (a < i ∨ a = i ∧ b < j+1) ↔ (a < i ∨ a = i ∧ b < j) := by omega
      rw [he]; exact old

theorem one_row (h : Room c) (hk : k < c.n) (hi : i < c.n)
    (p : Partial c k i 0 m) (e3 : register m 3 = k) (e4 : register m 4 = i) :
    Partial c k (i+1) 0 (act c (update (r 3) (r 4)) m) := by
  have iff := (test h hi hk (small h hi (by decide) e4) (small h hk (by decide) e3)).trans
    (p _ hi _ hk)
  rw [update,guard_act]
  split
  · rename_i z
    have no : ¬W c k i k := fun w => iff.mpr (.inl w) z
    intro a ha b hb
    rw [p _ ha _ hb]
    by_cases eq : a = i
    · subst a; simp [no]
    have : (a < i+1) ↔ a < i := by omega
    simp [this]
  · rename_i nz
    have ik := (iff.mp nz).elim id (fun w => w.2.1)
    suffices Partial c k i c.n (act c (sweepRow (r 3) (r 4)) m) ∧
        register (act c (sweepRow (r 3) (r 4)) m) 3 = k ∧
        register (act c (sweepRow (r 3) (r 4)) m) 4 = i by
      intro a ha b hb
      rw [this.1 _ ha _ hb]
      have he : (a < i ∨ a = i ∧ b < c.n) ↔ (a < i+1 ∨ a = i+1 ∧ b < 0) := by omega
      rw [he]
    unfold sweepRow
    apply each_inv h 5 _ (fun j s => Partial c k i j s ∧ register s 3 = k ∧ register s 4 = i)
      ⟨p,e3,e4⟩
    intro j hj s hs
    have e : register (setReg c s 5 j) 3 = k := (get_other h (by decide) (by decide)).trans hs.2.1
    have e' : register (setReg c s 5 j) 4 = i := (get_other h (by decide) (by decide)).trans hs.2.2
    exact ⟨cell_step h hk hi hj ik (hs.1.reg _ _) e e' (set_small h hj _ (by decide)),
      (reg_fixed h _ _ (by decide)).trans e,(reg_fixed h _ _ (by decide)).trans e'⟩

theorem closure (h : Room c) (ok : Valid c) :
    Exact c (act c close (act c seed (raw c))) c.n := by
  unfold close
  apply each_inv h 3 _ (fun k s => Exact c s k) (seed_exact h ok)
  intro k hk m hm
  let t := act c (each 4 (update (r 3))) (setReg c m 3 k)
  suffices Partial c k c.n 0 t ∧ register t 3 = k by
    intro a ha b hb
    simpa only [ha,true_or,true_and,W] using this.1 _ ha _ hb
  unfold t
  apply each_inv h 4 _ (fun i s => Partial c k i 0 s ∧ register s 3 = k)
  · refine ⟨?_,set_small h hk _ (by decide)⟩
    intro a ha b hb
    simp [mark_reg,hm _ ha _ hb]
  intro i hi s hs
  have e : register (setReg c s 4 i) 3 = k := (get_other h (by decide) (by decide)).trans hs.2
  exact ⟨one_row h hk hi (hs.1.reg _ _) e (set_small h hi _ (by decide)),
    (reg_fixed h _ _ (by decide)).trans e⟩
end ShortcutRAM.Pre
