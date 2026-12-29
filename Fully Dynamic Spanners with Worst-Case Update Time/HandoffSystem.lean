import HandoffEngine
namespace DynamicSpanners.Regroup.Link
open Finset Buffered
variable {V : Type*} [LinearOrder V] [Fintype V]

structure System (V : Type*) where
  master : Master V
  fleet : List (Replica V)

def create (K d x : ℕ) (us : List (List V)) : System V :=
  ⟨start V,us.map (boot K d x)⟩

/-- A single external edit. Every replica receives the same instruction
packet, serving exactly 1+P pulses (possibly idle) per instruction. -/
def update (K d B P : ℕ) (s : System V) (e : Edge V) : System V :=
  let z := dispatch K d s.master e
  ⟨z.1,s.fleet.map fun w => z.2.foldl (tick B P) w⟩

def steps (K d x B P : ℕ) (E : ℕ → Edge V) (us : List (List V)) : ℕ → System V
  | 0 => create K d x us
  | i+1 => update K d B P (steps K d x B P E us i) (E i)

def billed (K d P : ℕ) (s : System V) (e : Edge V) :=
  (dispatch K d s.master e).2.length * s.fleet.length * (1+P)

variable {K : ℕ} (d x B P : ℕ) (E : ℕ → Edge V)
theorem system_eq (hp : 0<K) (us : List (List V)) (i : ℕ) :
    let s := steps K d x B P E us i
    s.master = history K d E i ∧
    s.fleet = us.map fun xs => live K d x B P E xs (clock i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih
    have l := partial_packet hp d E i 91 le_rfl
    rw [List.take_of_length_le (length hp d E i).le] at l
    dsimp only
    rw [steps,update]
    simp only [a,b,List.map_map]
    refine ⟨rfl,?_⟩
    apply List.map_congr_left
    intro xs _
    rw [show clock (i+1)=clock i+91 by unfold clock;omega]
    unfold live
    rw [l,List.foldl_append];rfl

theorem cost (hp : 0<K) (us : List (List V)) (i : ℕ) :
    let s := steps K d x B P E us i
    s.master.1.graph = graph E i ∧
    billed K d P s (E i) = 91*us.length*(1+P) := by
  obtain ⟨a,b⟩ := system_eq d x B P E hp us i
  dsimp only
  rw [billed,a,b,List.length_map,(dispatch_ok hp (history_ok hp d E i).1 (E i)).2.2.1]
  exact ⟨(history_ok hp d E i).2,rfl⟩

def result (K d x B P : ℕ) (E : ℕ → Edge V) (i : ℕ) (us : List (List V)) :=
  chooseLive d (steps K d x B P E us i).fleet

theorem served_eq (hp : 0<K) (fit : K*B ≤ Fintype.card V*P)
    (i : ℕ) (us : List (List V)) {F : Book V} (ok : Success (tags K d E) d x B F (clock i) us) :
    let s := history K d E i
    let xs := select (tags K d E) d x B (clock i) us
    result K d x B P E i us =
      answer (graph E i) (s.1.book K) (s.2.book K) (seed x xs d) d := by
  rw [result,(system_eq d x B P E hp us i).2]
  exact live_correct d x B P E hp fit i us ok

theorem from_history (hp : 0<K) (i : ℕ) :
    let s := history K d E i
    Fits K (graph E i) (s.1.book K) ∧ Fits K (residual d (s.1.book K)) (s.2.book K) := by
  intro s
  obtain ⟨a,b⟩ := history_ok hp d E i
  have z : s.1.graph=graph E i := b
  have h : s.2.graph=residual d (s.1.book K) := a.2.2
  rw [←z,←h]
  exact ⟨fits_layout _ _ _ a.1,fits_layout _ _ _ a.2.1⟩

end DynamicSpanners.Regroup.Link
