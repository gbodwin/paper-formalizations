prelude
import Section35
namespace Flow36
open JointCover Host Fabric

structure Arc (V E : Type) where
  src : V
  dst : V
  tag : Option E
deriving Repr

abbrev Item (V E : Type) := Arc V E × Nat
abbrev Row (V E : Type) := List (Item V E)
abbrev Table (V E : Type) := List (Row V E)
abbrev Path (V E : Type) := List (Arc V E)
variable {V E : Type} {x : V} {r t : Row V E} {a : Item V E} {q : Nat}

def sum (r : Row V E) (w : Arc V E → Nat) := mass r fun a => a.2 * w a.1

def Valid (phys : E → V × V) (G : List E) (a : Arc V E) : Prop :=
  match a.tag with
  | none => a.src = a.dst
  | some e => e ∈ G ∧ (phys e = (a.src,a.dst) ∨ phys e = (a.dst,a.src))

def Good (phys : E → V × V) (G : List E) (r : Row V E) : Prop :=
  ∀ a ∈ r, 0 < a.2 → Valid phys G a.1

def back (a : Item V E) (q : Nat) (t : Row V E) :=
  if q < a.2 then (a.1,a.2-q)::t else t

variable [DecidableEq V]

def side (endpt : Arc V E → V) (r : Row V E) (x : V) :=
  sum r (fun e => hit x (endpt e))

def delta (x : V) (q : Nat) (y : V) := q * hit y x
def remove (f : V → Nat) (x : V) (q : Nat) (y : V) := f y - delta x q y

def pop (x : V) : Row V E → Option (Item V E × Row V E)
  | [] => none
  | a::r => if a.1.src = x ∧ 0 < a.2 then some (a,r) else
      (pop x r).map (fun z => (z.1,a::z.2))

theorem found (h : 0 < side Arc.src r x) :
    ∃ a t, pop x r = some (a,t) ∧ a.1.src = x ∧ 0 < a.2 ∧
      a ∈ r ∧ t ⊆ r ∧ t.length + 1 = r.length ∧
      ∀ w, sum r w = a.2*w a.1 + sum t w := by
  induction r with
  | nil => simp [side,sum] at h
  | cons b r ih =>
    by_cases hb : b.1.src = x ∧ 0 < b.2
    · exact ⟨b,r,by simp [pop,hb],hb.1,hb.2,List.mem_cons_self,
        fun _ he => List.mem_cons_of_mem _ he,rfl,fun _ => mcons _ _ _⟩
    · have hz : b.2 * hit x b.1.src = 0 := by
        by_cases he : b.1.src = x
        · have : b.2 = 0 := Nat.eq_zero_of_not_pos fun hp => hb ⟨he,hp⟩
          simp [this]
        · simp [hit,he]
      simp only [side,sum,mcons,hz,Nat.zero_add] at h
      obtain ⟨a,t,hp,hx,ha,hm,ht,hl,hw⟩ := ih h
      refine ⟨a,b::t,by simp [pop,hb,hp],hx,ha,List.mem_cons_of_mem _ hm,
        List.cons_subset_cons _ ht,by simp [hl],?_⟩
      intro w
      change b.2*w b.1 + sum r w = a.2*w a.1 + (b.2*w b.1 + sum t w)
      rw [hw,Nat.add_left_comm]

omit [DecidableEq V] in
theorem debit (hw : ∀ w, sum r w = a.2*w a.1 + sum t w) (hq : q ≤ a.2)
    (w : Arc V E → Nat) :
    sum r w = q*w a.1 + sum (back a q t) w := by
  rw [hw,back]
  split
  · change _ = _ + ((a.2-q)*w a.1 + sum t w)
    rw [← Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hq]
  · rw [show q = a.2 by omega]

theorem updated (hw : ∀ w, sum r w = a.2*w a.1 + sum t w) (hq : q ≤ a.2)
    (s : Arc V E → V) :
    side s (back a q t) = remove (side s r) (s a.1) q := by
  funext v
  unfold remove side delta
  rw [debit hw hq, Nat.add_sub_cancel_left]

theorem remove_delta (x : V) (n q : Nat) :
    remove (delta x n) x q = delta x (n-q) := by
  funext y
  simp [remove,delta,Nat.sub_mul]

end Flow36
