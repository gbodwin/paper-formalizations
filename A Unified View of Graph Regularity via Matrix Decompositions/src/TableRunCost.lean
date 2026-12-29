import TableRunScan
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic Algorithmic
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
variable (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ)

/-- A uniform bound for list lengths. It applies to executable representatives,
which need not be chosen as in the classical table. -/
theorem length_bound {c q h : ℕ} (hr : 0 < r) (hc : r ≤ c*q^2)
    (hh : h ≤ Nat.clog 2 (Fintype.card V)) (t : Dynamic.Tree V) :
    (build w C (resolution r h) t).1.length ≤
      2^(Fast.exponent c q)*(2*(Fintype.card V+1)^2) := by
  have u : resolution r h + 1 ≤ 2*r*(h+1) := by
    unfold resolution
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h1 := Learn.growth (show 0 < 2*r by omega) (2*r) h
  have h2 := (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (Learn.clog_bound _)
  have h3 := (Nat.pow_le_pow_left u (2*r)).trans
    (h1.trans (Nat.mul_le_mul (Fast.exponential hc) h2))
  exact (size w C _ t).trans ((Nat.mul_le_mul_left _ h3).trans_eq (by ring))

theorem pairs_bound {c q h : ℕ} (hr : 0 < r) (hc : r ≤ c*q^2)
    (hh : h ≤ Nat.clog 2 (Fintype.card V)) (l s : Dynamic.Tree V) :
    (build w C (resolution r h) l).1.length * (build w C (resolution r h) s).1.length ≤
      DPTime.ceiling (Fintype.card V) c q := by
  apply (Nat.mul_le_mul (length_bound w C hr hc hh l) (length_bound w C hr hc hh s)).trans
  let x := 2^Fast.exponent c q
  let y := 2*(Fintype.card V+1)^2
  have a := DPTime.separate (x^2) (y^2)
  unfold DPTime.ceiling
  rw [mul_comm 4,pow_mul]
  change x*y*(x*y) ≤ x^4 + y^4
  convert a using 1 <;> ring

def each (n : ℕ) := perCompare n n + (2*(n*n+1)+1)

theorem build_bound (hr : r ≤ Fintype.card V) {m : ℕ}
    (pairs : ∀ l s, (build w C d l).1.length * (build w C d s).1.length ≤ m)
    (t : Dynamic.Tree V) (ht : Valid t) :
    (build w C d t).2 + each (Fintype.card V)*DPTime.charge m ≤
      each (Fintype.card V)*(2*(nodes t).card*DPTime.charge m) := by
  let n := Fintype.card V
  let slot := each n*DPTime.charge m
  induction t with
  | leaf v =>
    simp only [nodes,card_singleton,build,zero_add,mul_one,two_mul,mul_add]
    exact Nat.le_add_right _ _
  | fork l s ih jh =>
    obtain ⟨hl,hs,dis⟩ := ht
    let U := labels l ∪ labels s
    let F := merge (build w C d l).1 (build w C d s).1
    have c1 : perCompare n r ≤ each n := by
      exact (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr)) 2).trans (Nat.le_add_right _ _)
    have c2 : F.length^2 ≤ DPTime.charge m := by
      unfold F DPTime.charge
      rw [merge_length]
      exact Nat.pow_le_pow_left ((pairs l s).trans (Nat.le_add_right _ _)) _
    have cmp : (compress (compareKeys w C d U) F).2 ≤ slot :=
      (compress_cost _ (cmp_le w C d U) F).2.trans (Nat.mul_le_mul c1 c2)
    have h := Nat.add_le_add (ih hl) (jh hs)
    rw [← labels_eq,labels,labels_eq,labels_eq,card_union_of_disjoint dis]
    rw [build]
    dsimp only
    rw [mul_add,add_mul,mul_add]
    unfold slot n U F at cmp
    omega

theorem solve_bound (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool)
    {c q : ℕ} (hr : 0 < r) (hn : r ≤ Fintype.card V) (hc : r ≤ c*q^2)
    (t : Dynamic.Tree V) (ht : Valid t) (hu : nodes t = univ)
    (hh : height t ≤ Nat.clog 2 (Fintype.card V)) :
    (solve B ok b w C (resolution r (height t)) t).2 ≤
      DPTime.bound (Fintype.card V) c q 0 0 (each (Fintype.card V)) := by
  let n := Fintype.card V
  let m := DPTime.ceiling n c q
  let d := resolution r (height t)
  have p := pairs_bound w C hr hc hh
  have z := build_bound w C d hn p t ht
  rw [hu,card_univ] at z
  have u : (build w C d t).1.length ≤ DPTime.charge m := by
    have h := p t t
    have l := (Nat.le_self_pow (by decide : 2 ≠ 0) (build w C d t).1.length)
    rw [sq] at l
    exact (l.trans h).trans ((Nat.le_add_right m 2).trans (Nat.le_self_pow (by decide) _))
  have v : 2*oneScore n b + 1 ≤ each n := by
    unfold oneScore each
    split <;> omega
  have sc := (scan_cost B ok b (build w C d t).1).trans (Nat.mul_le_mul u v)
  rw [mul_comm] at sc
  let f : Ratio.Solver V := fun _ _ => (solve B ok b w C d t).1
  have comp := DPTime.composition (R := (f,DPTime.schedule n c q 0))
    (n := n) (c := c) (q := q) (d := 0) le_rfl 0 (each n)
  simp only [DPTime.cost,DPTime.schedule,DPTime.poly,zero_add,zero_mul,add_zero] at comp
  exact ((Nat.add_le_add_left sc (build w C d t).2).trans z).trans comp

end GraphRegularity.TableRun
