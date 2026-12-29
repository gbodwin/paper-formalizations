import ReachabilityPreservers.OracleScan
namespace ReachabilityPreservers.MDGC.Sep
open Finset
variable {V : Type*} [LinearOrder V]

structure Answer (V : Type*) where
  form : List Atom
  plan : CutPlan V
  visits : ℕ

def collect (t : Tree V) (x : Rates) : List (V × V) → Answer V
  | [] => ⟨[],fun _ => (false,0),0⟩
  | p::s =>
    let u := scan (false,p.1) x [] none t
    let v := scan (true,p.2) x [] none t
    let d := collect t x s
    let b := decide (v.score < u.score)
    let w := if b then v else u
    ⟨w.form++d.form,fun i => if i=p then (b,w.pass) else d.plan i,
      u.visits+v.visits+d.visits⟩

structure Best (t : Tree V) (x : Rates) (s : List (V × V)) (d : Answer V) : Prop where
  visits : d.visits = s.length*(size t+size t)
  length : d.form.length ≤ s.length*size t
  member : d.plan ∈ choices t s
  exact_at : value x d.form = funds (fill x [] t) s.toFinset
  form_eq : ∀ y, value y d.form = ∑ p ∈ s.toFinset, branch p (d.plan p) (fill y [] t)

theorem combined (t : Tree V) (x : Rates) (s : List (V × V)) (n : s.Nodup) :
    Best t x s (collect t x s) := by
  induction s with
  | nil => constructor <;> simp [collect,value,choices,funds]
  | cons p s ih =>
    obtain ⟨ne,ns⟩ := List.nodup_cons.mp n
    have a := ih ns
    let u := scan (false,p.1) x [] none t
    let v := scan (true,p.2) x [] none t
    let b := decide (v.score < u.score)
    let w := if b then v else u
    have i : Correct _ x [] none t u := scanned _ _ _ _ _
    have j : Correct _ x [] none t v := scanned _ _ _ _ _
    have e : b ∈ [false,true] := by cases b <;> simp
    have m : w.pass ∈ cuts t := by unfold w;split <;> first | exact i.member | exact j.member
    have l : w.form.length ≤ size t := by unfold w;split <;> first | exact i.length | exact j.length
    have eq : value x w.form = min (load (false,p.1) 1 (fill x [] t))
        (load (true,p.2) 1 (fill x [] t)) := by
      change value x w.form = min (load (false,p.1) (read x none) _) (load _ (read x none) _)
      rw [← i.load_eq,← j.load_eq]
      by_cases h : v.score < u.score
      · simpa only [w,b,h,decide_true,↓reduceIte,min_eq_right h.le] using j.exact_at
      simpa only [w,b,h,decide_false,Bool.false_eq_true,↓reduceIte,min_eq_left (le_of_not_gt h)]
        using i.exact_at
    have f (y) : value y w.form = branch p (b,w.pass) (fill y [] t) := by
      unfold branch w
      split
      · exact j.form_eq _
      exact i.form_eq _
    have z : p ∉ s.toFinset := by simpa
    change Best _ _ _ ⟨w.form++(collect t x s).form,
      fun q => if q=p then (b,w.pass) else (collect t x s).plan q,
      u.visits+v.visits+(collect t x s).visits⟩
    constructor
    · dsimp only
      rw [i.visits,j.visits,a.visits,List.length_cons,Nat.succ_mul,add_comm]
    · dsimp only
      rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add a.length l
    · exact List.mem_map.mpr ⟨((b,w.pass),(collect t x s).plan),
        List.mem_product.mpr ⟨List.mem_product.mpr ⟨e,m⟩,a.member⟩,rfl⟩
    · dsimp only
      rw [funds,List.toFinset_cons,sum_insert z]
      simp only [value,List.map_append,List.sum_append]
      exact congrArg₂ (·+·) eq a.exact_at
    intro y
    simp only [List.toFinset_cons,sum_insert z,↓reduceIte,value,List.map_append,List.sum_append]
    apply congrArg₂ (·+·) (f y)
    apply (a.form_eq y).trans
    apply sum_congr rfl
    intro q h
    simp [ne_of_mem_of_not_mem h z]

variable [Fintype V]
theorem listing (Q : Graph V) : (Network.edges Q).Nodup ∧
    (Network.edges Q).toFinset = Q ∧ (Network.edges Q).length = Q.card := by
  have m : (Network.edges Q).Nodup := List.Nodup.filter _ (List.Nodup.product
    (sort_nodup _ (· ≤ ·)) (sort_nodup _ (· ≤ ·)))
  have e : (Network.edges Q).toFinset = Q := by ext; simp
  exact ⟨m,e,(List.toFinset_card_of_nodup m).symm.trans (congrArg Finset.card e)⟩

def oracle (t : Tree V) (Q : Graph V) (x : Rates) := collect t x (Network.edges Q)
theorem spec (t : Tree V) (Q : Graph V) (x : Rates) :
    let a := oracle t Q x
    a.visits = 2*Q.card*size t ∧ a.form.length ≤ Q.card*size t ∧
    a.plan ∈ choices t (Network.edges Q) ∧
    value x a.form = funds (fill x [] t) Q ∧
    ∀ y, value y a.form - 1 = cutRow t Q a.plan y := by
  obtain ⟨n,e,l⟩ := listing Q
  obtain ⟨v,b,m,h,f⟩ := combined t x _ n
  rw [l] at v b
  rw [e] at h
  simp only [e] at f
  exact ⟨v.trans (by ring),b,m,h,fun y => congrArg (· - 1) (f y)⟩
end ReachabilityPreservers.MDGC.Sep
