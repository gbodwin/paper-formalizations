import Minimal

namespace Steal.Relabel
variable {I J : Type}
def expr (p : I → I) : Expr I J → Expr I J
| .inp i => .inp (p i)
| .lit b => .lit b
| .reg j => .reg j
| .neg e => .neg (expr p e)
| .both a b => .both (expr p a) (expr p b)
| .either a b => .either (expr p a) (expr p b)
def layer (p : I → I) (L : Layer I J) :=
  L.map fun x => (x.1,expr p x.2)
def rename (p : I → I) (C : Circuit I J) : Circuit I J :=
  ⟨C.layers.map (layer p), expr p C.out⟩

theorem unchanged (C : Circuit I J) : rename id C = C := by
  have e (s : Expr I J) : expr id s = s := by induction s <;> simp_all [expr]
  have l : @layer I J id = id := by
    funext L
    simp [layer,e]
  simp [rename,l,e]

theorem same (p q : I → I) (l : ∀ i, q (p i) = i) (C : Circuit I J) (A : Hand I) :
    C.accept A ↔ (rename p C).accept (fun x => A (q x)) := by
  let B := fun i => A (q i)
  have eval (R : Hand J) (s : Expr I J) :
      (expr p s).eval B R = s.eval A R := by
    induction s <;> simp_all [expr,Expr.eval,B]
  have step (R : Hand J) (L : Layer I J) : runLayer B R (layer p L) = runLayer A R L := by
    funext j
    apply propext
    constructor
    · rintro ⟨s,m,h⟩
      obtain ⟨⟨k,t⟩,u,e⟩ := List.mem_map.mp m
      cases e
      exact ⟨_,u, (eval R t) ▸ h⟩
    · rintro ⟨s,m,h⟩
      exact ⟨_,List.mem_map.mpr ⟨(j,s),m,rfl⟩,(eval R s).symm ▸ h⟩
  have fold (Ls : List (Layer I J)) (R : Hand J) :
      (Ls.map (layer p)).foldl (runLayer B) R = Ls.foldl (runLayer A) R := by
    induction Ls generalizing R with
    | nil => rfl
    | cons L Ls ih => simp only [List.map_cons,List.foldl_cons,step,ih]
  change _ ↔ (expr p C.out).eval B ((C.layers.map (layer p)).foldl (runLayer B) nil)
  rw [fold,eval]
  rfl

structure Perm (I : Type) where
  p : I → I
  q : I → I
  left : ∀ i, q (p i) = i
  right : ∀ i, p (q i) = i

def iso (f : Perm I) (C : Circuit I J) :
    Family.Iso C.accept (rename f.p C).accept :=
  ⟨f.p,f.q,f.left,f.right,same _ _ f.left C⟩

end Steal.Relabel

namespace Steal.Six
theorem sameSyntax : Relabel.rename p A = B := by rfl
end Steal.Six

namespace Steal.Code.General
open Tapes Compute Relabel

/-- Definition 1.4 on a well-formed input with a legal first move.
    The permutation is a promise witness, never printed or used by the solver. -/
structure Query where
  I : Type
  J : Type
  xs : List I
  cover : Covers xs
  once : xs.Nodup
  live : xs ≠ []
  u : I → List Nat
  v : J → List Nat
  iu : ∀ x y, u x = u y → x = y
  iv : ∀ x y, v x = v y → x = y
  wire : ∀ x, u x = [0] ∨ u x = [1] ∨ ∃ a b c, u x = [2,a,b,c]
  reg : ∀ x, (v x).length = 4
  C : Circuit I J
  D : Circuit I J
  iso : ∃ f : Perm I, rename f.p C = D
  start : ¬ C.wins nil

theorem rightStart (q : Query) : ¬ q.D.wins nil := by
  obtain ⟨f,e⟩ := q.iso
  rw [← e]
  exact fun w => q.start (((Relabel.iso f q.C).forward nil).mpr w)

def problem : Search where
  Query := Query
  render q := (q.xs.flatMap fun i => 8 :: q.u i) ++
    encodeCircuit q.u q.v q.C ++ encodeCircuit q.u q.v q.D
  answers q y := ∃ i, q.u i = y ∧ optimalMove q.C q.D i

def includeQuery (s : Identical) : Query where
  I := s.I
  J := s.J
  xs := s.xs
  cover := s.cover
  once := s.once
  live := by
    obtain ⟨i,_⟩ := s.live
    have := s.cover i
    intro e; rw [e] at this; contradiction
  u := s.u
  v := s.v
  iu := s.iu
  iv := s.iv
  wire := s.wire
  reg := s.reg
  C := s.C
  D := s.C
  iso := ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,unchanged _⟩
  start := s.start

theorem exactEmbedding (s : Identical) :
    problem.render (includeQuery s) = SMMMove.render s ∧
    ∀ y, problem.answers (includeQuery s) y ↔ SMMMove.answers s y := ⟨rfl,fun _ => Iff.rfl⟩

theorem generalHard (hex : Hex.HexTheorem) (reisch : Reisch22) : BitHard problem := by
  intro L h
  obtain ⟨M,t,g,b,k⟩ := theorem15_bits hex reisch L h
  refine ⟨M,t,g,b,?_⟩
  intro x
  obtain ⟨a,q,z⟩ := k x
  exact ⟨a,includeQuery q,z⟩

instance eqI (q : Query) : DecidableEq q.I := byName _ q.iu
instance eqJ (q : Query) : DecidableEq q.J := byName _ q.iv

theorem fits (q : Query) :
    q.xs.length + (q.C.size+q.D.size) ≤ len problem q := by
  apply Nat.le_trans _ (streamLen _)
  change _ ≤ ((q.xs.flatMap fun i => 8 :: q.u i) ++
    encodeCircuit q.u q.v q.C ++ encodeCircuit q.u q.v q.D).length
  have := flatLen q.xs (fun i => 8 :: q.u i) (by simp)
  have := circuitLen q.u q.v q.C
  have := circuitLen q.u q.v q.D
  rw [List.length_append,List.length_append]
  omega

def Upper := ∀ q : Query,
    (∃ i, answer q.C q.D q.xs = some i ∧ problem.answers q (q.u i)) ∧
    (∀ i, Verified q.C q.D q.xs.length (ownStart q.xs i) ∧
          Verified q.D q.C q.xs.length (oppStart q.xs i)) ∧
    slots q.xs.length (q.C.size+q.D.size) ≤ slotBound (len problem q)

theorem upper : Upper := by
  intro q
  obtain ⟨i,a,b⟩ := answer_ok q.C q.D q.xs q.cover q.once q.live
  exact ⟨⟨i,a,i,rfl,b⟩,certified q.C q.D q.xs q.cover,
    Nat.le_trans (sizeBound _ _) (Nat.mul_le_mul (Nat.mul_le_mul_left 4
      (Nat.add_le_add_right (fits q) 10)) (Nat.add_le_add_right (fits q) 10))⟩

theorem general15 (hex : Hex.HexTheorem) (reisch : Reisch22) :
    BitHard problem ∧ Upper := ⟨generalHard hex reisch,upper⟩
end Steal.Code.General
