import Rounding
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m : Mem} {d : Nat}

def bitCode (b : Nat) : Cmd → Bool
 | .store a _ e => a%256 != b%256 || match e with
    | .lit 1 => true
    | _ => false
 | .seq p q => bitCode b p && bitCode b q
 | .guard _ p => bitCode b p
 | .loop _ _ _ p => b%256 != 0 && bitCode b p

theorem bit_run (h : Room c) (p : Cmd) (hb : bitCode d p = true) (z : Nat)
    (init : rd m d z ≤ 1) : rd (act c p m) d z ≤ 1 := by
  induction p generalizing m with
  | store a i e =>
    rw [store_act]
    by_cases ne : a%256 ≠ d%256
    · rw [read_other ne]; exact init
    have e1 : e = .lit 1 := by
      simp [bitCode,Classical.byContradiction ne] at hb
      split at hb <;> simp_all
    rw [e1,read_write,E.eval,ww,h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]
    split <;> omega
  | seq p q il ir =>
    simp only [bitCode,Bool.and_eq_true] at hb
    rw [seq_act]; exact ir hb.2 (il hb.1 init)
  | guard e p ih =>
    rw [guard_act]; split
    · exact init
    exact ih hb init
  | loop reg f e p ih =>
    simp only [bitCode,Bool.and_eq_true,bne_iff_ne] at hb
    simp only [act,Cmd.run]
    generalize min (f*(c.n+1)) (e.eval c m) = k
    induction k with
    | zero => exact init
    | succ k ik =>
      simp only [times]
      apply ih hb.2
      rw [read_other (Ne.symm hb.1)]
      exact ik

def rest := cover >>ₛ fourHop >>ₛ entries >>ₛ put 8 1 >>ₛ put 15 0
def full := prepare >>ₛ rest

theorem regroup (x y z : E → Cmd) (c : Config) (m : Mem) :
    act c (each 3 fun a => x a >>ₛ y a >>ₛ z a) m =
    act c (each 3 fun a => (x a >>ₛ y a) >>ₛ z a) m := by
  simp only [act,each,doFor,Cmd.run]
  generalize min (1*(c.n+1)) (N.eval c m) = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [times,ih]

theorem start_eq (c : Config) :
    start c = act c rest (act c orderTable (act c counts (act c close (act c seed (raw c))))) := by
  change act c (prepare >>ₛ rest) (raw c) = _
  let x := fun x => guard (((x+1)*(x+1)*(x+1)) <ₛ 8*N*N+1) (put 1 (x+1))
  let y := fun x => guard (((x+1)*(x+1)*(x+1)) <ₛ N+1) (put 2 (x+1))
  let p := fun _ : E => put 6 0
  let q := fun i => each 4 (aTest i)
  let z := fun i => store 4 i (r 6)
  let q' := fun i => each 4 (bTest i)
  let z' := fun i => store 3 (r 6) i
  have dec : prepare =
      (each 3 fun i => x i >>ₛ y i >>ₛ row i) >>ₛ close >>ₛ
      (each 3 fun i => p i >>ₛ q i >>ₛ z i) >>ₛ (each 3 fun i => p i >>ₛ q' i >>ₛ z' i) := rfl
  rw [dec]
  simp only [seq_act]
  rw [regroup x y row,regroup p q z,regroup p q' z']
  rfl

theorem bit_start (h : Room c) :
    ∀ b, (b=1 ∨ b=13 ∨ b=19) → ∀ z, rd (start c) b z ≤ 1 := by
  intro b hb z
  change rd (act c full (raw c)) _ _ ≤ _
  apply bit_run h _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel)
  suffices ∀ k, rd (load c k).1 b z ≤ 1 from this _
  intro k
  induction k with
  | zero => simp [load,rd]
  | succ k ih =>
    simp only [load]; split
    · exact ih
    rw [read_write,h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n)]
    split <;> omega

theorem prepared (h : Room c) (ok : Valid c) (hn : 8 ≤ c.n) :
    Exact c (start c) c.n ∧
    (∀ i < c.n, order c (start c) (pos c i) = i) ∧
    register (start c) 1 = best (8*c.n*c.n) c.n ∧
    register (start c) 2 = best c.n c.n := by
  rw [start_eq]
  have cl := closure h ok
  have cnt := counts_eq h cl
  have sc := scales h hn
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb
    unfold mark
    rw [frame _ rest _ (by decide +kernel),frame _ orderTable _ (by decide),frame _ counts _ (by decide)]
    exact cl _ ha _ hb
  · intro i hi
    unfold order
    rw [frame _ rest _ (by decide +kernel)]
    exact table_eq h cnt i hi
  · rw [reg_fixed h rest _ (by decide +kernel),reg_fixed h orderTable _ (by decide),
        reg_fixed h counts _ (by decide),reg_fixed h close _ (by decide)]
    exact sc.1
  · rw [reg_fixed h rest _ (by decide +kernel),reg_fixed h orderTable _ (by decide),
        reg_fixed h counts _ (by decide),reg_fixed h close _ (by decide)]
    exact sc.2

theorem edge_start (h : Room c) (ok : Valid c) {i j : Nat} (hi : i < c.n) (hj : j < c.n) :
    rd (start c) 1 (i*c.n+j) ≠ 0 ↔ G c i j := by
  have := bit_start h 1 (by decide) (i*c.n+j)
  have iff : rd (start c) 1 (i*c.n+j) = 1 ↔ G c i j := by
    change rd (act c full (raw c)) _ _ = 1 ↔ _
    rw [frame _ _ _ (by decide +kernel)]
    exact loaded h ok hi hj _ (Nat.le_refl _)
  rw [← iff]; omega
end ShortcutRAM.Pre
