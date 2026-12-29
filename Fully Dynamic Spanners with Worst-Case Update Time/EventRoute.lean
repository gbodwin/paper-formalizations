import EventRows
namespace DynamicSpanners.Events
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

structure Report (V : Type*) where
  tables : List (Graph V)
  minus : Graph V
  plus : Graph V
  work : ℕ

def target (s : ℕ) (add : Bool) (e : Edge V) (gs : List (Graph V)) :=
  if add then put s e gs else dropArc e gs

def focus (s : ℕ) (add : Bool) (e : Edge V) (g : Graph V) : Prop :=
  if add then (out g e.1).card < s else e ∈ g

instance (s : ℕ) (add : Bool) (e : Edge V) (g : Graph V) :
    Decidable (focus s add e g) := by unfold focus; infer_instance

theorem target_zero (s : ℕ) (add : Bool) (e : Edge V) : target s add e [] = [] := by
  cases add <;> rfl

theorem target_step (s : ℕ) (add : Bool) (e : Edge V) (g : Graph V) (gs : List (Graph V)) :
    target s add e (g::gs) = if focus s add e g then edit add e g :: gs
      else g :: target s add e gs := by
  cases add <;> simp [target,put,dropArc,focus,edit]

def larger (add : Bool) (e : Edge V) (g : Graph V) := if add then insert e g else g

def service (d : ℕ) (add : Bool) (e : Edge V) (g : Graph V) :=
  48 + 12*(scan (larger add e g) e.1 e.2).card +
    4*((stripe d e g).card + (stripe d e (edit add e g)).card)

def route (s d : ℕ) (add : Bool) (e : Edge V) : List (Graph V) → Report V
  | [] => ⟨[],∅,∅,0⟩
  | g::gs =>
    if focus s add e g then
      let h := edit add e g
      let x := stripe d e g
      let y := stripe d e h
      let m := x \ y
      let p := y \ x
      ⟨h::gs,screen d gs m,screen d gs p,
       1 + service d add e g + (m.card+p.card)*gs.length⟩
    else
      let r := route s d add e gs
      ⟨g::r.tables,screen d [g] r.minus,screen d [g] r.plus,
        1+r.work+(r.minus.card+r.plus.card)⟩

theorem route_ok (s d : ℕ) (add : Bool) (e : Edge V) (gs : List (Graph V)) :
    let r := route s d add e gs
    r.tables = target s add e gs ∧
    r.minus = remnant d gs \ remnant d r.tables ∧
    r.plus = remnant d r.tables \ remnant d gs := by
  induction gs with
  | nil => simp [route,target_zero,remnant,combine]
  | cons g gs ih =>
    simp only [route,target_step]
    split
    · obtain ⟨m,p⟩ := stripe_diff d e add g
      simp only [m,p,screen_ok,overlay]
      exact ⟨trivial,rfl,rfl⟩
    · obtain ⟨t,m,p⟩ := ih
      have one : remnant d [g] = B d g := union_empty _
      simp only [screen_ok,one,m,p,overlay,t]
      constructor
      · trivial
      constructor <;> simp only [remnant,List.map_cons,combine,union_comm]

theorem raw_size (d : ℕ) (add : Bool) (e : Edge V) (g : Graph V) :
    let h := edit add e g
    (stripe d e g \ stripe d e h).card + (stripe d e h \ stripe d e g).card ≤ 4 := by
  dsimp only
  rw [(stripe_diff d e add g).1,(stripe_diff d e add g).2]
  cases add
  · by_cases u : e ∈ g
    · have a := B_insert (g.erase e) d e.1 e.2
      rw [Prod.mk.eta,insert_erase u] at a
      exact Nat.add_le_add a.1 a.2
    · simp [edit,erase_eq_of_notMem u]
  · exact Nat.add_le_add (B_insert g d e.1 e.2).2 (B_insert g d e.1 e.2).1

theorem route_size (s d : ℕ) (add : Bool) (e : Edge V) (gs : List (Graph V)) :
    let r := route s d add e gs
    r.minus.card + r.plus.card ≤ 4 := by
  have small (gs : List (Graph V)) (x y : Graph V) :
      (screen d gs x).card + (screen d gs y).card ≤ x.card+y.card :=
    Nat.add_le_add (card_filter_le ..) (card_filter_le ..)
  induction gs with
  | nil => simp [route]
  | cons g gs ih =>
    simp only [route]
    split
    · exact (small ..).trans (raw_size d add e g)
    · exact (small ..).trans ih

theorem service_le {d W : ℕ} (add : Bool) (e : Edge V) (g : Graph V)
    (wd : d ≤ W) (bound : Degree (larger add e g) W) :
    service d add e g ≤ 48 + 40*W := by
  have := scan_size bound e.1 e.2
  have := stripe_size d e g
  have := stripe_size d e (edit add e g)
  unfold service
  omega

theorem route_work {s d W : ℕ} (add : Bool) (e : Edge V) (gs : List (Graph V))
    (ws : s ≤ W) (wd : d ≤ W) (slots : Slots W gs) :
    (route s d add e gs).work ≤ 48+40*W+5*gs.length := by
  induction gs with
  | nil => simp [route]
  | cons g gs ih =>
    have b := slots g (List.mem_cons_self ..)
    rw [route,List.length_cons]
    split
    next h =>
      have deg : Degree (larger add e g) W := by
        cases add
        · exact b
        · exact out_add b (Nat.lt_of_lt_of_le h ws)
      have small := Nat.mul_le_mul_right gs.length (raw_size d add e g)
      have bill := service_le add e g wd deg
      dsimp only at small ⊢
      omega
    next =>
      have a := ih fun u hu => slots u (List.mem_cons_of_mem _ hu)
      have small := route_size s d add e gs
      dsimp only at small ⊢
      omega

end DynamicSpanners.Events
