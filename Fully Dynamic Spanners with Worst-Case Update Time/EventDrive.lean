import EventBatch
namespace DynamicSpanners.Events
open Finset Plan
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem deliver {s d : ℕ} (add : Bool) (e : Edge V) (gs : List (Graph V))
    (packed : Packed s gs) (ok : legal add e (combine gs))
    (cap : Degree (edit add e (combine gs)) (gs.length*s)) :
    let r := route s d add e gs
    Packed s r.tables ∧ r.tables.length = gs.length ∧
      combine r.tables = edit add e (combine gs) := by
  dsimp only
  rw [(route_ok ..).1]
  cases add
  · have h : e ∈ combine gs := ok
    obtain ⟨a,b,c⟩ := drop_spec packed h
    exact ⟨a,c.length,b⟩
  · have h : e ∉ combine gs := ok
    have room : (out (combine gs) e.1).card < gs.length*s := by
      have inc : out (combine gs) e.1 ⊂ out (insert e (combine gs)) e.1 := by
        refine ⟨fun _ m => mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem (mem_filter.mp m).2⟩,
          fun k => h ?_⟩
        exact (mem_filter.mp (k (show e.2 ∈ out (insert e (combine gs)) e.1 by simp [out]))).2
      exact (card_lt_card inc).trans_le (cap _)
    obtain ⟨a,b,c⟩ := put_spec packed h room
    exact ⟨a,c.length.symm,b⟩

def widths (W : ℕ) : Plan → Prop
  | .base d => d ≤ W
  | .layer _ t d r => t ≤ W ∧ d ≤ W ∧ widths W r

def unit (W : ℕ) := 48+45*W

/-- Child dispatch uses only the reported endpoints. Each edit is processed in full
before the next one is started. Counts therefore include transient changes. -/
def drive : (p : Plan) → State V p → Bool → Edge V → Result (State V p)
  | .base d,g,b,e => ⟨edit b e g,1,service d b e g⟩
  | .layer s _ d r,(gs,q),b,e =>
    let z := route s d b e gs
    let tail := many (drive r) q (script z.minus z.plus)
    ⟨(z.tables,tail.state),1+tail.calls,z.work+tail.work⟩

theorem drive_ok {D W : ℕ} {p : Plan} (fit : p.Fits D) (bd : p.Bounded W D)
    (width : widths W p) : Step p D p.factor (unit W) (drive (V := V) p) := by
  induction p generalizing D with
  | base d =>
    intro g b e _ a _ n
    have big : Degree (larger b e g) W := by
      cases b
      · exact fun x => (a x).trans bd
      · exact fun x => (n x).trans bd
    have c := service_le b e g (d:=d) width big
    refine ⟨trivial,rfl,le_rfl,?_⟩
    change service d b e g ≤ unit W * 1
    unfold unit; omega
  | layer s t d r ih =>
    intro pair b e valid _ l n
    obtain ⟨gs,q⟩ := pair
    obtain ⟨cap,fit⟩ := fit
    obtain ⟨ws,bd⟩ := bd
    obtain ⟨wt,wd,width⟩ := width
    obtain ⟨packed,len,v,eq⟩ := valid
    let z := route s d b e gs
    obtain ⟨pa,j,g⟩ := deliver (d:=d) b e gs packed l
      (by rw [len]; exact fun x => (n x).trans cap)
    have len' : z.tables.length = t := j.trans len
    have a : Degree (r.input q) (t*d) := by rw [eq,←len]; exact remnant_degree d gs
    have u : Degree (remnant d z.tables) (t*d) := by rw [←len']; exact remnant_degree d z.tables
    have legalScript : Safe (t*d) (remnant d z.tables) (r.input q) (script z.minus z.plus) := by
      have h := safe_script a u
      obtain ⟨_,m,p⟩ := route_ok s d b e gs
      rw [eq] at h ⊢
      unfold z
      rw [m,p]
      exact h
    obtain ⟨good,rel,calls,work⟩ := batch (ih fit bd width) q _ _ v a legalScript
    have short : (script z.minus z.plus).length ≤ 4 := by
      simp only [script,List.length_append,List.length_map,(order_ok _).2.2]
      exact route_size ..
    have cost : z.work ≤ unit W := by
      have h := route_work b e gs ws wd (packed_slots packed ws)
      rw [len] at h
      unfold z unit
      omega
    simp only [drive,Plan.Valid,Plan.input,Plan.factor]
    refine ⟨⟨pa,len',good,rel⟩,g,Nat.add_le_add_left ?_ _,?_⟩
    · exact calls.trans ((Nat.mul_le_mul_left _ short).trans (Nat.mul_comm ..).le)
    · rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add cost work

def history (E : ℕ → Edge V) : ℕ → Graph V
  | 0 => ∅
  | i+1 => flip (history E i) (E i)

def contains (e : Edge V) : List (Graph V) → Bool
  | [] => false
  | g::gs => decide (e ∈ g) || contains e gs

omit [Fintype V] in
theorem contains_ok (e : Edge V) (gs : List (Graph V)) :
    contains e gs = decide (e ∈ combine gs) := by
  induction gs with
  | nil => simp [contains,combine]
  | cons g gs ih => simp [contains,combine,ih]

def missing (g : Graph V) (e : Edge V) := decide (e ∉ g)

def absent : (p : Plan) → State V p → Edge V → Bool
  | .base _,g,e => missing g e
  | .layer _ _ _ _,(gs,_),e => !(contains e gs)

omit [Fintype V] in
theorem absent_ok (p : Plan) (q : State V p) (e : Edge V) :
    absent p q e = decide (e ∉ p.input q) := by
  cases p with
  | base => rfl
  | layer =>
    obtain ⟨gs,_⟩ := q
    by_cases h : e ∈ combine gs <;> simp [absent,contains_ok,input,h]

def tick (p : Plan) (q : State V p) (e : Edge V) :=
  drive p q (absent p q e) e

def run (p : Plan) (E : ℕ → Edge V) : ℕ → State V p
  | 0 => p.start
  | i+1 => (tick p (run p E i) (E i)).state

theorem tick_ok {W : ℕ} {p : Plan} (s : Step p (Fintype.card V) p.factor (unit W) (drive (V:=V) p))
    (q : State V p) (v : p.Valid q) (e : Edge V) :
    let z := tick p q e
    p.Valid z.state ∧ p.input z.state = flip (p.input q) e ∧
      z.calls ≤ p.factor ∧ z.work ≤ unit W*z.calls := by
  rw [tick,absent_ok]
  exact s q _ e v (fun _ => card_le_univ _) (by by_cases h : e ∈ p.input q <;> simp [legal,h])
    (fun _ => card_le_univ _)

theorem run_ok {W : ℕ} {p : Plan} (s : Step p (Fintype.card V) p.factor (unit W) (drive (V:=V) p))
    (E : ℕ → Edge V) (i : ℕ) :
    p.Valid (run p E i) ∧ p.input (run p E i) = history E i := by
  induction i with
  | zero => exact initial _
  | succ i ih =>
    obtain ⟨v,eq,_⟩ := tick_ok s _ ih.1 (E i)
    rw [ih.2] at eq
    exact ⟨v,eq⟩
end DynamicSpanners.Events
