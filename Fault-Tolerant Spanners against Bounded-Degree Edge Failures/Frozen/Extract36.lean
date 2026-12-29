prelude
import Row36
namespace Flow36
open JointCover Host Fabric

variable {V E : Type}
def cells (T : Table V E) := mass T List.length

def bill : Table V E → (Nat → Arc V E → Nat) → Nat
  | [],_ => 0
  | r::T,w => sum r (w 0) + bill T (fun i => w (i+1))

def price : Path V E → (Nat → Arc V E → Nat) → Nat
  | [],_ => 0
  | a::p,w => w 0 a + price p (fun i => w (i+1))

inductive Chain (phys : E → V × V) (G : List E) : V → V → Path V E → Prop
  | nil (x : V) : Chain phys G x x []
  | cons {a : Arc V E} {p : Path V E} {y : V} :
    Valid phys G a → Chain phys G a.dst y p → Chain phys G a.src y (a::p)

variable [DecidableEq V]
def Balance (phys : E → V × V) (G : List E) (out : V → Nat) :
    Table V E → (V → Nat) → Prop
  | [],f => f = out
  | r::T,f => side Arc.src r = f ∧ Good phys G r ∧ Balance phys G out T (side Arc.dst r)

structure Chunk (V E : Type) where
  amt : Nat
  path : Path V E
  rest : Table V E
deriving Repr

def takePath (x : V) (cap : Nat) : Table V E → Chunk V E
  | [] => ⟨cap,[],[]⟩
  | r::T =>
    match pop x r with
    | none => ⟨0,[],[]⟩
    | some (a,t) =>
      let z := takePath a.1.dst (min cap a.2) T
      ⟨z.amt,a.1::z.path,back a z.amt t::z.rest⟩

variable {phys : E → V × V} {G : List E} {x y : V} {T : Table V E}
  {f : V → Nat} {n cap : Nat}

structure Step (phys : E → V × V) (G : List E) (T : Table V E) (f : V → Nat)
    (x y : V) (n cap : Nat) (z : Chunk V E) : Prop where
  pos : 0 < z.amt
  limit : z.amt ≤ cap
  path : Chain phys G x y z.path
  hops : z.path.length = T.length
  length : z.rest.length = T.length
  next : Balance phys G (delta y (n-z.amt)) z.rest (remove f x z.amt)
  weak : cells z.rest ≤ cells T
  strict : z.amt < cap → cells z.rest < cells T
  account : ∀ w, bill T w = z.amt * price z.path w + bill z.rest w

theorem take_correct (bal : Balance phys G (delta y n) T f)
    (hx : 0 < f x) (hc : 0 < cap) :
    Step phys G T f x y n cap (takePath x cap T) := by
  induction T generalizing f x cap with
  | nil =>
    rw [Balance] at bal
    have eq : x = y := by
      apply Classical.byContradiction
      intro he
      simp [bal,delta,hit,Ne.symm he] at hx
    subst x
    rw [takePath]
    refine ⟨hc,Nat.le_refl _,.nil _,rfl,rfl,?_,Nat.le_refl _,fun h => False.elim (Nat.lt_irrefl _ h),?_⟩
    · rw [Balance,bal,remove_delta]
    · simp [bill,price]
  | cons r T ih =>
    rw [Balance] at bal
    obtain ⟨hf,hg,ht⟩ := bal
    subst f
    obtain ⟨a,t,hp,hs,ha,hm,sub,hl,hw⟩ := found hx
    subst x
    have had : 0 < side Arc.dst r a.1.dst := by
      unfold side
      rw [hw]
      simp [hit];omega
    let z := takePath a.1.dst (min cap a.2) T
    have hz : Step phys G T (side Arc.dst r) a.1.dst y n (min cap a.2) z :=
      ih ht had (by omega)
    have le := hz.limit
    have hq : z.amt ≤ a.2 := by omega
    have old := hz.weak
    have weak : (back a z.amt t).length ≤ r.length := by
      unfold back
      split
      · rw [List.length_cons,hl];exact Nat.le_refl _
      · omega
    have next : Good phys G (back a z.amt t) := by
      intro u hu hd
      unfold back at hu
      split at hu
      · rcases List.mem_cons.mp hu with rfl|hu
        · exact hg a hm ha
        · exact hg _ (sub hu) hd
      · exact hg _ (sub hu) hd
    rw [takePath,hp]
    change Step _ _ _ _ _ _ _ _ ⟨z.amt,a.1::z.path,back a z.amt t::z.rest⟩
    refine ⟨hz.pos,Nat.le_trans le (Nat.min_le_left _ _),.cons (hg _ hm ha) hz.path,
      congrArg Nat.succ hz.hops,congrArg Nat.succ hz.length,?_,?_,?_,?_⟩
    · simp only [Balance,updated hw hq]
      exact ⟨True.intro,next,hz.next⟩
    · exact Nat.add_le_add weak old
    · change z.amt < cap → (back a z.amt t).length + cells z.rest < r.length + cells T
      intro h
      by_cases hu : z.amt < a.2
      · have := hz.strict (by omega)
        omega
      · simp only [back,hu,ite_false]
        omega
    · intro w
      simp only [bill,price]
      rw [debit hw hq,hz.account,Nat.mul_add]
      omega

end Flow36
