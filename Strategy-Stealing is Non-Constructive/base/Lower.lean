import Probe
namespace Steal.Single
open Code
variable {b : Base} {a : Op} {s t : Store} {p o : Bits} {u n B L : Nat}

def Small (s : Store) (o : Bits) (B : Nat) := (∀ k, s k ≤ B) ∧ o.length ≤ B
theorem Small.more (h : Small s o B) (e : B ≤ L) : Small s o L :=
  ⟨fun j => Nat.le_trans (h.1 j) e,Nat.le_trans h.2 e⟩
theorem Run.grow (r : Run b a s t p u) (h : Small s o B) : Small t (o++p) (B+u) := by
  induction r generalizing o B with
  | @inc s x =>
    constructor
    · intro j; unfold putR; split
      · exact Nat.succ_le_succ (h.1 x)
      · exact Nat.le_succ_of_le (h.1 j)
    · simpa using Nat.le_succ_of_le h.2
  | clear =>
    constructor
    · intro j; unfold putR; split
      · exact Nat.zero_le _
      · exact Nat.le_succ_of_le (h.1 j)
    · simpa using Nat.le_succ_of_le h.2
  | out => exact ⟨(h.more (Nat.le_succ _)).1, by simpa using Nat.succ_le_succ h.2⟩
  | seq _ _ ih jh | again _ _ _ ih jh =>
    rw [← List.append_assoc]
    exact (jh (ih h)).more (by omega)
  | yes _ _ ih | no _ _ ih | more _ _ ih => exact (ih h).more (by omega)
  | done => rw [List.append_nil]; exact h.more (by omega)

def Inner (n : Nat) (b : Base) (s t : Store) (o v : Bits) (k : Nat) : Op → Prop
| .loop g a => ∃ j, Exec (.loop g.check (.seq back (.seq (lower a) (seek g.go))))
    (view n b s o (g.distance s)) (view n b t v (g.distance t)) j ∧
    2*g.distance s+1 + (j+(2*g.distance t+1)) ≤ k
| _ => True
def Real (n : Nat) (b : Base) (s t : Store) (o v : Bits) (k : Nat) (a : Op) :=
  Exec (lower a) (view n b s o 0) (view n b t v 0) k ∧ Inner n b s t o v k a

theorem Real.more {v : Bits} (h : Real n b s t o v B a) (e : B ≤ L) :
    Real n b s t o v L a := by
  refine ⟨h.1.more e,?_⟩
  cases a <;> try exact True.intro
  obtain ⟨k,q,d⟩ := h.2
  exact ⟨k,q,Nat.le_trans d e⟩
theorem finishLoop {g : Test} {v : Bits} (w : g.width ≤ n)
    (h : Inner n b s t o v B (.loop g a)) : Real n b s t o v B (.loop g a) := by
  refine ⟨?_,h⟩
  obtain ⟨k,q,d⟩ := h
  rw [lower]
  exact (Exec.seq (g.probe b s o w).1 (.seq q (backView _ _ _ _))).more d

theorem distBound (g : Test) (h : Small s o B) (l : B ≤ L) : g.distance s ≤ L+1 := by
  cases g <;> simp only [Test.distance]
  · exact Nat.le_trans (Nat.min_le_left _ _) ((h.more (Nat.le_succ_of_le l)).1 _)
  · exact Nat.le_trans (Nat.min_le_left _ _) ((h.more (Nat.le_succ_of_le l)).1 _)
  · omega
  · exact (h.more (Nat.le_succ_of_le l)).1 _

theorem Run.lowered (r : Run b a s t p u) (h : Small s o B) (l : B+u ≤ L) (w : a.width ≤ n) :
    Real n b s t o (o++p) (u*(4*L+10)) a := by
  induction r generalizing o B with
  | @inc s x =>
    simp only [Op.width] at w
    rw [List.append_nil,Nat.one_mul]
    exact ⟨(incOK b s o x (by omega)).more (by have := h.1 x; omega),True.intro⟩
  | @clear s x =>
    simp only [Op.width] at w
    rw [List.append_nil,Nat.one_mul]
    exact ⟨(clearOK b s o x (by omega)).more (by have := h.1 x; omega),True.intro⟩
  | @out s v =>
    rw [Nat.one_mul]
    exact ⟨(emitOK b s o v).more (by have := h.2; omega),True.intro⟩
  | seq r _ ih jh =>
    simp only [Op.width] at w
    rw [← List.append_assoc,Nat.add_mul]
    exact ⟨.seq (ih h (by omega) (by omega)).1 (jh (r.grow h) (by omega) (by omega)).1,True.intro⟩
  | @yes g a c s t p i e _ ih | @no g a c s t p i e _ ih =>
    simp only [Op.width] at w
    have d := distBound g h (by omega : B ≤ L)
    obtain ⟨f,v⟩ := g.probe b s o (by omega : g.width ≤ n)
    rw [Nat.succ_mul]
    refine ⟨?_,True.intro⟩
    rw [lower]
    first
    | exact (Exec.seq f (.yes (v.trans e) (.seq (backView _ _ _ _) (ih h (by omega) (by omega)).1))).more (by omega)
    | exact (Exec.seq f (.no (v.trans e) (.seq (backView _ _ _ _) (ih h (by omega) (by omega)).1))).more (by omega)
  | @done g a s e =>
    simp only [Op.width] at w
    have d := distBound g h (by omega : B ≤ L)
    rw [List.append_nil,Nat.one_mul]
    apply finishLoop (by omega)
    exact ⟨1,.done ((g.probe b s o (by omega : g.width ≤ n)).2.trans e),by omega⟩
  | @again g a s t v p q i j e r _ ih jh =>
    simp only [Op.width] at w
    have d := distBound g h (by omega : B ≤ L)
    have W : g.width ≤ n := by omega
    have start := (g.probe b s o W).2.trans e
    have mid := (g.probe b t (o++p) W).1
    obtain ⟨k,recRun,le⟩ := (jh (r.grow h) (by omega) (by rw [Op.width]; omega)).2
    rw [← List.append_assoc,Nat.succ_mul,Nat.add_mul]
    apply finishLoop W
    exact ⟨_,.again start (.seq (backView _ _ _ _) (.seq (ih h (by omega) (by omega)).1 mid)) recRun,by omega⟩
  | more _ e ih => exact (ih h (by omega) w).more (Nat.mul_le_mul_right _ e)
end Steal.Single
