import Preserved

namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m : Mem} {i j k u v : Nat}

def Valid (c : Config) := ∀ p ∈ c.input, p.1 < c.n ∧ p.2 < c.n
def raw (c : Config) := (load c c.input.size).1
def G (c : Config) := present c c.input.size

def W (c : Config) : Nat → Nat → Nat → Prop
  | 0, a,b => a = b ∨ G c a b
  | k+1, a,b => W c k a b ∨ W c k a k ∧ W c k k b

def mark (c : Config) (m : Mem) (a b : Nat) := word c (rd m 2 (a*c.n+b)) ≠ 0
def Exact (c : Config) (m : Mem) (k : Nat) :=
  ∀ a < c.n, ∀ b < c.n, mark c m a b ↔ W c k a b

theorem input_bit (h : Room c) (t a : Nat) : rd (load c t).1 1 a ≤ 1 := by
  induction t with
  | zero => simp [load,rd]
  | succ t ih =>
    simp only [load]; split
    · exact ih
    rw [read_write,h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]
    split <;> omega

def tests (x : E) :=
  let a := x+1
  guard (a*a*a <ₛ 8*N*N+1) (put 1 a) >>ₛ
  guard (a*a*a <ₛ N+1) (put 2 a)
def row (x : E) := each 4 fun y => store 2 (ix x y) (edge x y + (x =ₛ y))
def seed := each 3 fun x => tests x >>ₛ row x

theorem small (h : Room c) (hi : i < c.n) {d : Nat} (hd : d ≤ 64) (he : register m d = i) :
    (r d).eval c m = i := (reg_eval h hd (by omega)).trans he

theorem set_small (h : Room c) (hi : i < c.n) (m : Mem) {d : Nat} (hd : d ≤ 64) :
    register (setReg c m d i) d = i := set_get h hd (by omega)

theorem mark_reg (c : Config) (m : Mem) (d x a b : Nat) :
    mark c (setReg c m d x) a b ↔ mark c m a b := by
  unfold mark setReg; rw [read_other (by decide : 0%256 ≠ 2%256)]

def Filled (c : Config) (i j : Nat) (m : Mem) :=
  (∀ z, rd m 1 z = rd (raw c) 1 z) ∧
  ∀ a < c.n, ∀ b < c.n, (a < i ∨ a = i ∧ b < j) → (mark c m a b ↔ W c 0 a b)

theorem seed_exact (h : Room c) (ok : Valid c) : Exact c (act c seed (raw c)) 0 := by
  suffices Filled c c.n 0 (act c seed (raw c)) from fun a ha b hb => this.2 _ ha _ hb (.inl ha)
  unfold seed
  apply each_inv h 3 _ (fun i => Filled c i 0)
  · exact ⟨fun _ => rfl,fun _ _ _ _ ha => by omega⟩
  intro i hi s hs
  rw [seq_act]
  let t := act c (tests (r 3)) (setReg c s 3 i)
  suffices Filled c i c.n (act c (row (r 3)) t) ∧ register (act c (row (r 3)) t) 3 = i from
    ⟨this.1.1,fun a ha b hb e => this.1.2 a ha b hb (by omega)⟩
  unfold row
  apply each_inv h 4 _ (fun j w => Filled c i j w ∧ register w 3 = i)
  · refine ⟨⟨fun z => ?_,fun a ha b hb e => ?_⟩,?_⟩
    · unfold t setReg; rw [frame _ _ _ (by decide),read_other (by decide : 0%256 ≠ 1%256),hs.1]
    · unfold t mark setReg; rw [frame _ _ _ (by decide),read_other (by decide : 0%256 ≠ 2%256)]
      exact hs.2 a ha b hb e
    · unfold t; rw [reg_fixed h _ _ (by decide)]; exact set_small h hi _ (by decide)
  intro j hj w hw
  let y := setReg c w 4 j
  have hi3 : register y 3 = i := (get_other h (by decide : 4 ≤ 64) (by decide)).trans hw.2
  have e3 := small h hi (by decide) hi3
  have e4 := small h hj (by decide : 4 ≤ 64) (set_small h hj w (by decide))
  have e := eval_index h hi hj e3 e4
  have same (z) : rd y 1 z = rd (raw c) 1 z :=
    (read_other (by decide : 0%256 ≠ 1%256)).trans (hw.1.1 z)
  rw [store_act,e]
  refine ⟨⟨fun z => (read_other (by decide : 2%256 ≠ 1%256)).trans (same z),?_⟩,
    (read_other (by decide : 2%256 ≠ 0%256)).trans hi3⟩
  intro a ha b hb hab
  unfold mark
  rw [read_write,h.fits (addr_le hi hj)]
  by_cases he : i*c.n+j = a*c.n+b
  · obtain ⟨rfl,rfl⟩ := (distinct hj hb).mp he
    rw [ite_eq_left ⟨rfl,rfl⟩,ww,evaladd]
    have bound : rd (raw c) 1 (i*c.n+j) ≤ 1 := input_bit h _ _
    have input : rd (raw c) 1 (i*c.n+j) = 1 ↔ G c i j := loaded h ok hi hj _ (Nat.le_refl _)
    unfold edge
    rw [E.eval,e,same,h.fits (by omega : rd (raw c) 1 (i*c.n+j) ≤ _+4*c.n*c.n*c.n),
      E.eval,e3,e4,Op.apply,W,← input]
    split <;> simp only [ww,h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),
      h.fits (by omega : 0 ≤ _+4*c.n*c.n*c.n)] <;>
      first | (rw [h.fits (by omega : rd (raw c) 1 (i*c.n+j)+1 ≤ _+4*c.n*c.n*c.n)]; omega) | (rw [h.fits (by omega : rd (raw c) 1 (i*c.n+j)+0 ≤ _+4*c.n*c.n*c.n)]; omega)
  · rw [ite_eq_right (fun h => he h.2)]; unfold setReg; rw [read_other (by decide : 0%256 ≠ 2%256)]
    rw [distinct hj hb] at he
    exact hw.1.2 a ha b hb (by omega)
end ShortcutRAM.Pre
