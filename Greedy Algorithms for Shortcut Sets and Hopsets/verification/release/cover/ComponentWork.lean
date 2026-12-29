import ComponentProgram

namespace ShortcutRAM.Components
open Cmd E
variable {c : Config} {m : Mem} {k : Nat}

theorem word_le (c : Config) (x : Nat) : word c x ≤ x := by
  rw [word_eq];exact Nat.mod_le _ _

theorem input_count (n ell : Nat) (edges : Records) :
    rd (loadInput n ell edges).1 1 2 ≤ edges.size := by
  unfold loadInput
  dsimp only
  rw [read_write,show word (config n edges) 2=2 from rfl,ite_eq_left (by decide)]
  exact word_le _ _

theorem input_work (n ell : Nat) (edges : Records) :
    (loadInput n ell edges).2 = 36+32*edges.size := by
  have h (c : Config) (i : Nat) : (readPairs c i).2 = 4+32*i := by
    induction i with
    | zero => rfl
    | succ j ih => rw [readPairs];dsimp only;rw [ih];omega
  unfold loadInput;dsimp only;rw [h];omega

theorem bound_number (h : rd m 1 2 ≤ k) : number.eval c m ≤ k := by
  change word c (rd m 1 2) ≤ _
  exact Nat.le_trans (word_le _ _) h

theorem bound_steps (h : rd m 1 2 ≤ k) : (5*number).eval c m ≤ 5*k := by
  change word c (5*number.eval c m) ≤ _
  exact Nat.le_trans (word_le _ _) (Nat.mul_le_mul_left _ (bound_number h))

def Budget (p : Cmd) (a : Nat) :=
  ∀ c m k, rd m 1 2 ≤ k → (p.run c m).2 ≤ a*(1+k)

theorem combine {p q : Cmd} {a b : Nat} (h : Budget p a) (g : Budget q b)
    (safe : avoids 1 p) : Budget (p >>ₛ q) (a+b+1) := by
  intro c m k r
  have u := h c m k r
  have v := g c (act c p m) k (by rw [frame c p m safe];exact r)
  change (p.run c m).2+(q.run c (act c p m)).2+1 ≤ _
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem flat_loop {rep : Nat} {e : E} {p : Cmd}
    (he : ∀ (c : Config) m k, rd m 1 2 ≤ k → e.eval c m ≤ 5*k)
    (low : e.work ≤ 100) (fixed : p.cost.d=0) (bound : p.cost.k ≤ 10000) :
    Budget (.loop 9 rep e p) 60000 := by
  intro c m k r
  have step (s : Mem) : (p.run c s).2 ≤ 10000 :=
    Nat.le_trans (run_le c p s) (by rw [Poly.bound,fixed,Nat.pow_zero,Nat.mul_one];exact bound)
  let t := min (rep*(c.n+1)) (e.eval c m)
  have z : t ≤ 5*k := Nat.le_trans (Nat.min_le_right _ _) (he c m k r)
  have v := times_le c 9 (p.run c) m 10000 step t
  change e.work+6+(times c 9 (p.run c) m t).2 ≤ _
  omega

theorem program_work : Budget program 250000 := by
  have input (c : Config) (m : Mem) (k : Nat) (h : rd m 1 2 ≤ k) : number.eval c m ≤ 5*k :=
    Nat.le_trans (bound_number h) (by omega)
  have steps (c : Config) (m : Mem) (k : Nat) := @bound_steps c m k
  have b : Budget build 60000 := flat_loop input (by decide) (by decide) (by decide)
  have u : Budget (walk false) 60000 := flat_loop steps (by decide) (by decide) (by decide)
  have v : Budget (walk true) 60000 := flat_loop steps (by decide) (by decide) (by decide)
  have j : Budget joinLines 60000 := flat_loop input (by decide) (by decide) (by decide)
  have f : Budget finish 1024 := by
    intro c m k _
    have d : finish.cost.d=0 := by decide
    have h : finish.cost.k ≤ 1024 := by decide
    exact Nat.le_trans (run_le c finish m) (by rw [Poly.bound,d,Nat.pow_zero,Nat.mul_one];omega)
  have bill := combine b (combine u (combine v (combine j f (by decide)) (by decide))
    (by decide)) (by decide)
  intro c m k r
  exact Nat.le_trans (bill c m k r) (Nat.mul_le_mul_right _ (by decide))

theorem sparse_work (n ell : Nat) (edges : Records) :
    (transform n ell edges).2 ≤ 250040*(1+edges.size) := by
  have h := program_work (config n edges) _ _ (input_count n ell edges)
  unfold transform;dsimp only;rw [input_work];omega

end ShortcutRAM.Components
