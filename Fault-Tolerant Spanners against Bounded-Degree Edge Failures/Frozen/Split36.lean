prelude
import Extract36
namespace Flow36
open JointCover Host Fabric

abbrev Pack (V E : Type) := List (Nat × Path V E)
variable {V E : Type} [DecidableEq V] {phys : E → V × V} {G : List E} {x y : V}
  {T : Table V E} {f : V → Nat} {n fuel : Nat}

theorem empty_bill (bal : Balance phys G (delta y 0) T f)
    (zero : ∀ v, f v = 0) (w : Nat → Arc V E → Nat) : bill T w = 0 := by
  induction T generalizing f w with
  | nil => rfl
  | cons r T ih =>
    rw [Balance] at bal
    have all : ∀ u, sum r u = 0 := by
      intro u
      have hz : ∀ a ∈ r, a.2 = 0 := by
        intro a ha
        have h := summand ha (fun b => b.2 * hit a.1.src b.1.src)
        change _ ≤ side Arc.src r a.1.src at h
        rw [bal.1,zero] at h
        simpa [hit] using h
      unfold sum
      rw [list_congr (g := fun _ => 0) (fun a ha => by rw [hz a ha,Nat.zero_mul]),mconst,Nat.mul_zero]
    rw [bill,all,ih bal.2.2 (fun _ => all _),Nat.add_zero]

def peel (x : V) : Nat → Nat → Table V E → Pack V E
  | 0,_,_ => []
  | k+1,n,T =>
    if n = 0 then [] else
    let z := takePath x n T
    (z.amt,z.path) :: peel x k (n-z.amt) z.rest

def split (x : V) (n : Nat) (T : Table V E) := peel x (max (cells T) 1) n T

structure Exact (phys : E → V × V) (G : List E) (T : Table V E)
    (x y : V) (n : Nat) (P : Pack V E) : Prop where
  value : mass P Prod.fst = n
  support : P.length ≤ max (cells T) 1
  chain : ∀ z ∈ P, 0 < z.1 ∧ Chain phys G x y z.2 ∧ z.2.length = T.length
  flows : ∀ w, bill T w = mass P (fun z => z.1 * price z.2 w)

theorem peel_ok (bal : Balance phys G (delta y n) T (delta x n))
    (enough : n = 0 ∨ max (cells T) 1 ≤ fuel) :
    Exact phys G T x y n (peel x fuel n T) := by
  induction fuel generalizing T n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    refine ⟨rfl,Nat.zero_le _,by simp [peel],fun w => ?_⟩
    exact empty_bill bal (fun _ => Nat.zero_mul _) w
  | succ k ih =>
    rw [peel]
    split
    next hn =>
      subst n
      exact ⟨rfl,Nat.zero_le _,by simp,fun w => empty_bill bal (fun _ => Nat.zero_mul _) w⟩
    next hn =>
      let z := takePath x n T
      have hz : Step phys G T (delta x n) x y n n z :=
        take_correct bal (by simp [delta,hit];omega) (by omega)
      have lt := hz.strict
      have dec : z.amt < n → max (cells z.rest) 1 < max (cells T) 1 := by
        intro h
        have step := lt h
        have large : 1 ≤ cells z.rest := by
          have hr := hz.next
          rw [remove_delta] at hr
          have hp : 0 < delta x (n-z.amt) x := by simp [delta,hit];omega
          cases he : z.rest with
          | nil =>
            have hl := hz.length
            rw [he,List.length_nil] at hl
            have : T = [] := List.length_eq_zero_iff.mp hl.symm
            simp [z,this,takePath] at h
          | cons r rs =>
            rw [he,Balance] at hr
            rw [← hr.1] at hp
            obtain ⟨_,t,_,_,_,_,_,size,_⟩ := found hp
            change 1 ≤ r.length + cells rs
            omega
        omega
      have rem := hz.next
      rw [remove_delta] at rem
      have rest := ih rem (by
        by_cases h : z.amt < n
        · have := dec h;omega
        · omega)
      change Exact _ _ _ _ _ _ ((z.amt,z.path)::peel x k (n-z.amt) z.rest)
      refine ⟨?_,?_,?_,?_⟩
      · rw [mcons,rest.value]
        exact Nat.add_sub_of_le hz.limit
      · rw [List.length_cons]
        by_cases h : z.amt < n
        · exact Nat.le_trans (Nat.succ_le_succ rest.support) (dec h)
        · have zero : n-z.amt = 0 := by omega
          rw [zero]
          cases k <;> simp [peel] <;> omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨hz.pos,hz.path,hz.hops⟩
        · obtain ⟨hp,ht,hl⟩ := rest.chain a ha
          exact ⟨hp,ht,hl.trans hz.length⟩
      · intro w
        rw [hz.account,rest.flows,mcons]

theorem decompose (bal : Balance phys G (delta y n) T (delta x n)) :
    Exact phys G T x y n (split x n T) :=
  peel_ok bal (.inr (Nat.le_refl _))
end Flow36
