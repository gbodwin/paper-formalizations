import OnlineReachabilityPreservers.WindowStripGroup

/-! Test a product at its own sequence of levels. The state initially
vanishes except at the empty word. Each shift extends support by at most
one position and activates the next coordinate of the test. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
variable {n limit d : ℕ}

abbrev Letter (n d : ℕ) := Fin n × ZMod d
abbrev Word (n d : ℕ) := List (Letter n d)

def read (limit : ℕ) (l : Word n d) : Group n limit d :=
  (l.map fun u => shift limit u.1 u.2).prod

@[simp] theorem read_nil : read limit ([] : Word n d) = 1 := rfl
@[simp] theorem read_cons (u : Letter n d) (l : Word n d) :
    read limit (u::l) = shift limit u.1 u.2 * read limit l := rfl

def seed : State n limit d := fun w => if w.val = [] then 1 else 0

theorem outside (l : Word n d) (w : Test n limit) (far : l.length < w.val.length) :
    read limit l seed w = 0 := by
  induction l generalizing w with
  | nil =>
    have ne : w.val ≠ [] := by intro e; simp [e] at far
    simp [seed,ne]
  | cons u l ih =>
    have hr : l.length < (rest w).val.length := by
      change l.length < w.val.tail.length
      rw [List.length_tail]
      simp only [List.length_cons] at far
      omega
    simp only [read_cons,Equiv.Perm.mul_apply,shift_apply,move,gate,
      ih _ hr,ih w (by simp only [List.length_cons] at far;omega)]
    simp

theorem reached [Nontrivial (ZMod d)] (l : Word n d)
    (active : ∀ u ∈ l, u.2 ≠ 0) (w : Test n limit)
    (eq : w.val = l.map Prod.fst) : read limit l seed w ≠ 0 := by
  induction l generalizing w with
  | nil => simp [seed,eq]
  | cons u l ih =>
    have hit : read limit l seed (rest w) ≠ 0 :=
      ih (fun v hv => active v (List.mem_cons_of_mem _ hv)) _ (by simp [rest,eq])
    have far : l.length < w.val.length := by simp [eq]
    have hd : w.val.head? = some u.1 := by simp [eq]
    simp [shift_apply,move,gate,hit,hd,outside _ _ far,active u (by simp)]

theorem no_loop [Nontrivial (ZMod d)] (l : Word n d)
    (active : ∀ u ∈ l, u.2 ≠ 0) (steps : (l.map Prod.fst).IsChain Apart)
    (size : l.length ≤ limit) (ne : l ≠ []) : read limit l ≠ 1 := by
  let w : Test n limit := ⟨l.map Prod.fst,by simpa,steps⟩
  intro e
  have h := reached l active w rfl
  rw [e,Equiv.Perm.one_apply] at h
  exact h (by simp [seed,w,ne])

end OnlineReachabilityPreservers.WindowStrip
