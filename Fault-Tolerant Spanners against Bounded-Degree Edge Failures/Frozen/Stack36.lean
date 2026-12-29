prelude
import Stage36
namespace Flow36
open JointCover Host Fabric
variable {V E : Type} {phys : E → V × V} {G : List E} {x y : V}
  {p : Path V E} {P : Pack V E} {T U : Table V E} {L q : Nat}

/-- Record a q-fold directed walk, then add idle steps at its target. -/
def strand (y : V) (L q : Nat) (p : Path V E) : Table V E :=
  p.map (fun a => [(a,q)]) ++ List.replicate (L-p.length) [(⟨y,y,none⟩,q)]

def stack (y : V) (L : Nat) : Pack V E → Table V E
  | [] => List.replicate L []
  | (q,p)::P => List.zipWith (· ++ ·) (strand y L q p) (stack y L P)

variable [DecidableEq V] [DecidableEq E]
def Plus (f g : V → Nat) := fun x => f x + g x

omit [DecidableEq E] in
theorem combine {f g a b : V → Nat}
    (h : Balance phys G a T f) (k : Balance phys G b U g)
    (hl : T.length = U.length) :
    Balance phys G (Plus a b) (List.zipWith (· ++ ·) T U) (Plus f g) ∧
    ∀ w, bill (List.zipWith (· ++ ·) T U) w = bill T w + bill U w := by
  induction T generalizing U f g with
  | nil =>
    cases U with
    | nil =>
      rw [Balance] at h k
      subst f;subst g
      exact ⟨rfl,fun _ => rfl⟩
    | cons => contradiction
  | cons r T ih =>
    cases U with
    | nil => contradiction
    | cons s U =>
      rw [Balance] at h k
      obtain ⟨hh,hw⟩ := ih h.2.2 k.2.2 (Nat.succ.inj hl)
      have add (w : Arc V E → Nat) : sum (r++s) w = sum r w + sum s w := appMass _ _ _
      have eq (d : Arc V E → V) : side d (r++s) = Plus (side d r) (side d s) :=
        funext fun _ => add _
      rw [List.zipWith_cons_cons,Balance,eq,eq,h.1,k.1]
      refine ⟨⟨rfl,?_,hh⟩,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact h.2.1 z hz
        · exact k.2.1 z hz
      · intro w
        rw [bill,bill,bill,hw,add]
        omega

omit [DecidableEq E] in
theorem endsOf (a : Arc V E) (q : Nat) : side Arc.dst [(a,q)] = delta a.dst q := by
  funext v;simp [side,sum,delta]

theorem strand_ok (hp : Chain phys G x y p) (hl : p.length ≤ L) (q : Nat) :
    (strand y L q p).length = L ∧
    Balance phys G (delta y q) (strand y L q p) (delta x q) ∧
    ∀ e, bill (strand y L q p) (fun _ => cost e) = q * mass p (cost e) := by
  induction hp generalizing L with
  | nil y =>
    induction L with
    | zero => exact ⟨rfl,rfl,by simp [strand,bill]⟩
    | succ L ih =>
      obtain ⟨h1,h2,h3⟩ := ih (Nat.zero_le _)
      have eq : strand (E := E) y (L+1) q [] = [(⟨y,y,none⟩,q)]::strand y L q [] := by
        simp [strand,List.replicate_succ]
      rw [eq,Balance]
      refine ⟨congrArg Nat.succ h1,⟨?_,?_,?_⟩,?_⟩
      · funext v;simp [side,sum,delta]
      · intro u hu _
        obtain rfl := List.mem_singleton.mp hu
        rfl
      · rw [endsOf];exact h2
      · intro e
        rw [bill,h3]
        simp [sum,cost]
  | @cons a p y ha _ ih =>
    cases L with
    | zero => contradiction
    | succ L =>
      obtain ⟨h1,h2,h3⟩ := ih (Nat.le_of_succ_le_succ hl)
      have eq : strand y (L+1) q (a::p) = [(a,q)]::strand y L q p := by simp [strand]
      rw [eq,Balance]
      refine ⟨congrArg Nat.succ h1,⟨?_,?_,?_⟩,?_⟩
      · funext v;simp [side,sum,delta]
      · intro u hu _
        obtain rfl := List.mem_singleton.mp hu
        exact ha
      · rw [endsOf];exact h2
      · intro e
        rw [bill,h3,mcons,Nat.mul_add]
        simp [sum]

/-- Every finite weighted collection of short paths admits a table with
exactly the same physical usage. No ordering or prefix conditions on routes. -/
theorem represent (paths : ∀ z ∈ P, Chain phys G x y z.2 ∧ z.2.length ≤ L) :
    (stack y L P).length = L ∧
    Balance phys G (delta y (mass P Prod.fst)) (stack y L P) (delta x (mass P Prod.fst)) ∧
    ∀ e, bill (stack y L P) (fun _ => cost e) = mass P (fun z => z.1 * mass z.2 (cost e)) := by
  induction P with
  | nil =>
    induction L with
    | zero =>
      refine ⟨rfl,?_,fun _ => rfl⟩
      rw [stack,List.replicate_zero,Balance]
      funext v
      simp [delta]
    | succ L ih =>
      obtain ⟨hl,hs,he⟩ := ih (by simp)
      rw [stack,List.replicate_succ,Balance]
      rw [stack] at hs he
      refine ⟨by simp,⟨?_,by simp [Good],?_⟩,?_⟩
      · funext v;simp [side,sum,delta]
      · have h0 : side (E := E) Arc.dst [] = delta x 0 := by funext v;simp [side,sum,delta]
        rw [h0]
        exact hs
      · intro e
        rw [bill,he]
        rfl
  | cons z P ih =>
    obtain ⟨hl,hs,he⟩ := ih fun _ hz => paths _ (List.mem_cons_of_mem _ hz)
    obtain ⟨hp,hz⟩ := paths z List.mem_cons_self
    obtain ⟨ll,bl,wb⟩ := strand_ok hp hz z.1
    obtain ⟨hb,wh⟩ := combine bl hs (ll.trans hl.symm)
    have dd (v : V) : Plus (delta v z.1) (delta v (mass P Prod.fst)) = delta v (z.1+mass P Prod.fst) :=
      funext fun _ => (Nat.add_mul _ _ _).symm
    rw [dd,dd] at hb
    rw [stack,mcons]
    refine ⟨by simp [hl,ll],hb,?_⟩
    intro e
    rw [wh,wb,he,mcons]
end Flow36
