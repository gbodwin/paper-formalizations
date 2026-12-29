import Std

/- A bounded-word direct-address machine. The hash map is only a sparse
   simulator of the zero-filled banks. Work counts operations on the RAM.
   Programs contain no calls to host computations, sorting or graph oracles. -/
namespace ShortcutRAM

abbrev Records := Array (Nat × Nat)
abbrev Mem := Std.HashMap (Nat × Nat) Nat

structure Config where
  n : Nat
  input : Records

def Config.bits (c : Config) := 160 + 6 * (c.n + c.input.size + 2).log2
def Config.modulus (c : Config) := 2 ^ c.bits
def word (c : Config) (x : Nat) := if x < 4611686018427387904 then x else x % c.modulus

theorem word_eq (c : Config) (x : Nat) : word c x = x % c.modulus := by
  have h : 2^62 ≤ c.modulus := Nat.pow_le_pow_right (by decide) (by unfold Config.bits; omega)
  unfold word
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rfl
def rd (m : Mem) (bank index : Nat) := m.getD (bank % 256,index) 0
def wr (c : Config) (m : Mem) (bank index x : Nat) :=
  m.insert (bank % 256,word c index) (word c x)

inductive Op where | add | sub | mul | div | rem | lt | eq | small | big
  deriving Repr

def Op.apply : Op → Nat → Nat → Nat
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .div, x, y => x/y
  | .rem, x, y => x%y
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0
  | .small, x, y => min x y
  | .big, x, y => max x y

inductive E where
  | size
  | lit (v : Nat)
  | atWord (bank : Nat) (addr : E)
  | bin (op : Op) (a b : E)
  deriving Repr

instance (k : Nat) : OfNat E k := ⟨.lit k⟩
instance : Add E := ⟨.bin .add⟩
instance : Sub E := ⟨.bin .sub⟩
instance : Mul E := ⟨.bin .mul⟩
instance : Div E := ⟨.bin .div⟩
instance : Mod E := ⟨.bin .rem⟩

def E.eval (c : Config) (m : Mem) : E → Nat
  | .size => word c c.n
  | .lit v => word c v
  | .atWord b a => word c (rd m b (a.eval c m))
  | .bin op a b => word c (op.apply (a.eval c m) (b.eval c m))

def E.work : E → Nat
  | .size | .lit _ => 1
  | .atWord _ a => a.work + 3
  | .bin _ a b => a.work + b.work + 4

theorem eval_fits (c : Config) (m : Mem) (a : E) : a.eval c m < c.modulus := by
  have h : 0 < c.modulus := Nat.two_pow_pos _
  cases a <;> simp only [E.eval,word_eq] <;> exact Nat.mod_lt _ h

inductive Cmd where
  | store (bank : Nat) (index value : E)
  | seq (left right : Cmd)
  | guard (test : E) (yes : Cmd)
  | loop (reg factor : Nat) (count : E) (body : Cmd)
  deriving Repr

abbrev Result := Mem × Nat

def times (c : Config) (reg : Nat) (body : Mem → Result) (m : Mem) : Nat → Result
  | 0 => (m,1)
  | i+1 =>
    let r := times c reg body m i
    let t := body (wr c r.1 0 reg i)
    (t.1,r.2+t.2+8)

def Cmd.run (c : Config) : Cmd → Mem → Result
  | .store b i x, m => (wr c m b (i.eval c m) (x.eval c m),i.work+x.work+4)
  | .seq a b, m =>
    let u := a.run c m
    let v := b.run c u.1
    (v.1,u.2+v.2+1)
  | .guard test body, m =>
    if test.eval c m = 0 then (m,test.work+2) else
      let u := body.run c m
      (u.1,test.work+2+u.2)
  | .loop reg f count body, m =>
    let u := times c reg (body.run c) m (min (f*(c.n+1)) (count.eval c m))
    (u.1,count.work+6+u.2)

structure Poly where
  k : Nat
  d : Nat
  deriving Repr

def Poly.bound (p : Poly) (n : Nat) := p.k*(n+1)^p.d

def Cmd.cost : Cmd → Poly
  | .store _ i x => ⟨i.work+x.work+4,0⟩
  | .seq a b => ⟨a.cost.k+b.cost.k+1,max a.cost.d b.cost.d⟩
  | .guard test body => ⟨test.work+2+body.cost.k,body.cost.d⟩
  | .loop _ f count body => ⟨count.work+7+(body.cost.k+8)*f,body.cost.d+1⟩

theorem times_le (c : Config) (reg : Nat) (body : Mem → Result) (m : Mem)
    (b : Nat) (h : ∀ s, (body s).2 ≤ b) (i : Nat) :
    (times c reg body m i).2 ≤ 1+(b+8)*i := by
  induction i with
  | zero => simp [times]
  | succ i ih =>
    rw [times,Nat.mul_succ]
    have := h (wr c (times c reg body m i).1 0 reg i)
    dsimp only
    omega

theorem scale (n a d : Nat) : a ≤ a*(n+1)^d :=
  Nat.le_mul_of_pos_right a (Nat.one_le_pow d _ (Nat.succ_pos _))

theorem run_le (c : Config) (p : Cmd) (m : Mem) :
    (p.run c m).2 ≤ p.cost.bound c.n := by
  induction p generalizing m with
  | store b i x => simp [Cmd.run,Cmd.cost,Poly.bound]
  | seq a b ha hb =>
    let d := max a.cost.d b.cost.d
    have u := Nat.le_trans (ha m) (Nat.mul_le_mul_left a.cost.k (Nat.pow_le_pow_right
      (Nat.succ_pos c.n) (Nat.le_max_left a.cost.d b.cost.d)))
    have v := Nat.le_trans (hb (a.run c m).1) (Nat.mul_le_mul_left b.cost.k (Nat.pow_le_pow_right
      (Nat.succ_pos c.n) (Nat.le_max_right a.cost.d b.cost.d)))
    simp only [Cmd.run,Cmd.cost,Poly.bound,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add u v) (scale _ _ d)
  | guard t a ih =>
    simp only [Cmd.run,Cmd.cost,Poly.bound,Nat.add_mul]
    have h := ih m
    unfold Poly.bound at h
    have := scale c.n (t.work+2) a.cost.d
    rw [Nat.add_mul] at this
    split <;> dsimp only <;> omega
  | loop r f count a ih =>
    have h := times_le c r (a.run c) m (a.cost.bound c.n) ih
      (min (f*(c.n+1)) (count.eval c m))
    have hv : a.cost.bound c.n+8 ≤ (a.cost.k+8)*(c.n+1)^a.cost.d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.le_refl _) (scale _ _ _)
    have hx := Nat.mul_le_mul hv (Nat.min_le_left (f*(c.n+1)) (count.eval c m))
    rw [← Nat.mul_assoc,Nat.mul_right_comm (a.cost.k+8) _ f,Nat.mul_assoc,
      ← Nat.pow_succ] at hx
    change _ ≤ (a.cost.k+8)*f*(c.n+1)^(a.cost.d+1) at hx
    have := scale c.n (count.work+7) (a.cost.d+1)
    simp only [Cmd.run,Cmd.cost,Poly.bound]
    rw [Nat.add_mul]
    omega

/-- Raw input scan into bank 1. The packed address stride is n.
    Count all input reads and suppress diagonal records. -/
def load (c : Config) : Nat → Result
  | 0 => (∅,4)
  | r+1 =>
    let m := load c r
    let e := c.input[r]?.getD (0,0)
    (if e.1 = e.2 then m.1 else wr c m.1 1 (e.1*c.n+e.2) 1,m.2+20)

theorem load_work (c : Config) (r : Nat) : (load c r).2 = 4+20*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [load,ih,Nat.mul_succ,Nat.add_assoc]

def execute (c : Config) (p : Cmd) : Result :=
  let m := load c c.input.size
  let r := p.run c m.1
  (r.1,m.2+r.2+4)

theorem execute_le (c : Config) (p : Cmd) :
    (execute c p).2 ≤ 8+20*c.input.size+p.cost.bound c.n := by
  simp only [execute,load_work]
  have := run_le c p (load c c.input.size).1
  omega
end ShortcutRAM
