import Unique

namespace Steal.Code.Stream
open Tapes Readback
variable {M : TM} {x : Bits} {k : Nat} {v : Bool} {a : Table} {t : Poly}

theorem stuck (h : M.halt x k v) (n : Nat) (le : k ≤ n) : M.run x n = M.run x k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases e : k = n+1
    · rw [e]
    rw [TM.run,ih (by omega)]
    unfold TM.halt at h
    generalize M.run x k = y at *
    cases y
    simp only at h ⊢
    rw [h]

/-- Read the declared table at the halted head. Ignore tape garbage after it. -/
def readTable (s : List Sym) : Bits :=
  let b := s.map (fun i => i.getD false)
  let n := (header b).1.length
  b.take (n + (1+n*(n*2)))

theorem front (h : M.outputs t x a) :
    readTable (M.run x (t.atN x.length)).2.right = a.bits := by
  obtain ⟨i,l,z,eq,_⟩ := h
  rw [stuck z _ l]
  let s := (M.run x i).2.right
  have bits : s = a.bits.map some ++ s.drop a.bits.length := by
    rw [← eq]; exact (List.take_append_drop _ _).symm
  let r := (s.drop a.bits.length).map (fun i => i.getD false)
  have decoded : s.map (fun i => i.getD false) = a.bits ++ r := by
    conv => lhs; rw [bits,List.map_append,List.map_map]
    simp [r,Function.comp_def]
  have hp : (header (a.bits ++ r)).1.length = a.n := by
    change (header ((marks a.n ++ false :: data a) ++ r)).1.length = _
    rw [List.append_assoc,List.cons_append,parse,marksLen]
  change readTable s = _
  simp only [readTable,decoded,hp,← tableLength]
  exact List.take_left

theorem rightBudget (M : TM) (x : Bits) (k : Nat) :
    (M.run x k).2.right.length ≤ x.length + 2*k := by
  induction k with
  | zero => simp [TM.run]
  | succ k ih =>
    rw [TM.run]
    generalize M.run x k = y at *
    obtain ⟨q,t⟩ := y
    simp only at ih ⊢
    cases M.action q t.get with
    | inl => simp only; omega
    | inr z =>
      obtain ⟨a,b,d⟩ := z
      rcases d with _|(_|_) <;> simp [Tape.write] <;> omega

def readCharge (n : Nat) := 10*(n+1)*(n+1)
def scanPoly (t : Poly) : Poly :=
  let s := Poly.add (.add .var (.mul (.c 2) t)) (.c 1)
  .mul (.mul (.c 10) s) s
theorem scanBound (M : TM) (t : Poly) (x : Bits) :
    readCharge (M.run x (t.atN x.length)).2.right.length ≤ (scanPoly t).atN x.length := by
  have a := Nat.add_le_add_right (rightBudget M x (t.atN x.length)) 1
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 10 a) a

/-- The controller uses its fixed front-end clock, then one transducer.
    Its input is just x. The result is an oracle query and the charged time. -/
def controller (M : TM) (t : Poly) (p : Prog) (x : Bits) : Bits × Nat :=
  let k := t.atN x.length
  let z := machine p (readTable (M.run x k).2.right)
  (z.1,k+z.2+1+readCharge (M.run x k).2.right.length)

def valid (P : Search) (b : Bits) := ∃ q, stream (P.render q) = b
def accepts (P : Search) (b r : Bits) :=
  ∃ q y, stream (P.render q) = b ∧ stream y = r ∧ P.answers q y

theorem agrees {P : Search} (h : Faithful P) (q : P.Query) (y : List Nat) :
    accepts P (stream (P.render q)) (stream y) ↔ P.answers q y := by
  constructor
  · rintro ⟨a,w,e,f,u⟩
    have eq := stream_injective _ _ f
    subst w
    exact (h a q e y).mp u
  · exact fun z => ⟨q,y,rfl,rfl,z⟩

def Hard (P : Search) :=
  ∀ L, PSPACE L → ∃ M : TM, ∃ t : Poly, ∃ p : Prog, ∃ budget : Poly, ∀ x,
    let b := controller M t p x
    b.2 ≤ budget.atN x.length ∧ valid P b.1 ∧
      (∃ r, accepts P b.1 r) ∧
      ∀ r, accepts P b.1 r → (r.headD false = true ↔ L x)

theorem bitsOnly {P : Search} (f : Faithful P) (h : BitHard P) : Hard P := by
  intro L g
  obtain ⟨M,t,p,b,post⟩ := h L g
  refine ⟨M,t,p,.add b (scanPoly t),?_⟩
  intro x
  obtain ⟨a,q,z,e,c,⟨y,s⟩,d⟩ := post x
  simp only [controller,front z,e]
  refine ⟨Nat.add_le_add c (scanBound M t x),⟨q,rfl⟩,⟨_,(agrees f q y).mpr s⟩,?_⟩
  rintro _ ⟨u,v,k,rfl,w⟩
  exact d v ((f u q k v).mp w)

theorem theorem15 (hex : Hex.HexTheorem) (reisch : Reisch22) :
    (Hard SMMMove ∧ Storage.smmBits) ∧ (Hard General.problem ∧ General.Upper) := by
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := hardness15 hex reisch
  exact ⟨⟨bitsOnly a b,c⟩,bitsOnly d e,f⟩

theorem theorem18 (grier : Grier27) : Hard MPMove ∧ Storage.mpBits := by
  obtain ⟨a,b,c⟩ := hardness18 grier
  exact ⟨bitsOnly a b,c⟩
end Steal.Code.Stream
