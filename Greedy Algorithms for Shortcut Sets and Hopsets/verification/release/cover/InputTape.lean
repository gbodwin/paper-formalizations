import LineReduction

namespace ShortcutRAM.Components
open Cmd E

theorem small_word (c : Config) {v : Nat} (h : v ≤ 64+16*c.n) : word c v = v := by
  let k := (c.n+c.input.size+2).log2
  have l : c.n+c.input.size+2 < 2^(k+1) := Nat.lt_log2_self
  have p : 2^(6+(k+1)) ≤ c.modulus :=
    Nat.pow_le_pow_right (by decide) (by unfold Config.bits;dsimp [k];omega)
  rw [Nat.pow_add,show 2^6=64 from rfl] at p
  rw [word_eq,Nat.mod_eq_of_lt (by omega)]

theorem input_pairs (c : Config) (h : c.input.size ≤ c.n)
    (range : ∀ e ∈ c.input, e.1 < c.n ∧ e.2 < c.n) (k : Nat) (hk : k ≤ c.input.size)
    (j : Nat) (hj : j < k) :
    let m := (readPairs c k).1
    let e := c.input[j]?.getD (0,0)
    rd m 1 (3+2*j) = e.1 ∧ rd m 1 (4+2*j) = e.2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hjk : k < c.input.size := hk
    have e := range c.input[k] (Array.getElem_mem hjk)
    rw [readPairs]
    dsimp only
    simp only [read_write,small_word c (v:=4+2*k) (by omega),small_word c (v:=3+2*k) (by omega),
      true_and]
    by_cases eq : k=j
    · subst j
      simp only [Array.getElem?_eq_getElem hjk,Option.getD_some,ite_true,
        ite_eq_right (by omega : ¬4+2*k=3+2*k),small_word c (v:=c.input[k].1) (by omega),
        small_word c (v:=c.input[k].2) (by omega),and_self]
    have r := ih (by omega) (by omega)
    simp only [ite_eq_right (by omega : ¬4+2*k=3+2*j),ite_eq_right (by omega : ¬4+2*k=4+2*j),
      ite_eq_right (by omega : ¬3+2*k=3+2*j),ite_eq_right (by omega : ¬3+2*k=4+2*j)]
    exact r

theorem header (n ell : Nat) (edges : Records) (hl : ell ≤ n) :
    let m := (loadInput n ell edges).1
    rd m 1 0=n ∧ rd m 1 1=ell ∧ rd m 1 2=edges.size := by
  let c := config n edges
  have big : c.n=n+edges.size := rfl
  simp [loadInput,read_write,←show c=config n edges from rfl,
    small_word c (v:=n) (by omega),small_word c (v:=ell) (by omega),
    small_word c (v:=edges.size) (by omega),show word c 0=0 from rfl,
    show word c 1=1 from rfl,show word c 2=2 from rfl]

theorem endpoints (n ell : Nat) (edges : Records)
    (range : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (j : Nat) (hj : j < edges.size) :
    let m := (loadInput n ell edges).1
    let e := edges[j]?.getD (0,0)
    rd m 1 (3+2*j) = e.1 ∧ rd m 1 (4+2*j) = e.2 := by
  let c := config n edges
  have h : ∀ e ∈ c.input, e.1 < c.n ∧ e.2 < c.n := by
    intro e he
    have := range e he
    change e.1 < n+edges.size ∧ e.2 < n+edges.size
    omega
  have hp := input_pairs c (by simp [c,config]) h edges.size (Nat.le_refl _) j hj
  change rd (wr c (wr c (wr c (readPairs c edges.size).1 1 0 n) 1 1 ell) 1 2 edges.size)
    1 (3+2*j) = _ ∧ rd (wr c (wr c (wr c (readPairs c edges.size).1 1 0 n) 1 1 ell)
    1 2 edges.size) 1 (4+2*j) = _
  simp only [read_write,show word c 0=0 from rfl,show word c 1=1 from rfl,show word c 2=2 from rfl,
    true_and,ite_eq_right (by omega : ¬0=3+2*j),ite_eq_right (by omega : ¬1=3+2*j),
    ite_eq_right (by omega : ¬2=3+2*j),ite_eq_right (by omega : ¬0=4+2*j),
    ite_eq_right (by omega : ¬1=4+2*j),ite_eq_right (by omega : ¬2=4+2*j)]
  exact hp
end ShortcutRAM.Components
