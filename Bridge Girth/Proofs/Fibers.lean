import OrderedPrices
set_option autoImplicit false
namespace Bridge.Clean.Hop.Box
variable {m k : Nat}

abbrev Cell (m : Nat) := Fin 11 → Fin m
abbrev Base (m : Nat) := Fin 10 → Fin m
abbrev Line (m : Nat) := Fin 11 × Base m
abbrev Point (m : Nat) := Cell m × Nat

def dir (r : Nat) : Fin 11 := if h : r < 11 then ⟨r,h⟩ else 0
def project (a : Cell m) (i : Fin 11) : Base m :=
  fun j => if j.val=i.val then a 10 else a j.castSucc
def through (a : Cell m) (i : Fin 11) : Line m := (i,project a i)
def label (a : Cell m) (r : Nat) := through a (dir r)

variable {a b : Cell m} {i j : Fin 11} {q : Line m} {x y z : Point m}
theorem recover (h : project a i = project b i) (ne : j ≠ i) : a j = b j := by
  by_cases lt : j.val < 10
  · have n : j.val ≠ i.val := fun e => ne (Fin.ext e)
    simpa [project,n] using congrFun h ⟨j.val,lt⟩
  have eq : j=10 := Fin.ext (by change j.val = 10; omega)
  have t : i.val < 10 := by omega
  subst j
  simpa [project] using congrFun h ⟨i.val,t⟩

def onLine (q : Line m) (x : Point m) :=
  q.2=project x.1 q.1 ∧ inc Trade.rows q.1.val x.2

def step (q : Line m) (x y : Point m) :=
  onLine q x ∧ onLine q y ∧ ((x.1 q.1).val < (y.1 q.1).val ∨
    (x.1=y.1 ∧ Trade.F q.1.val x.2 y.2))

theorem fixed (h : step q x y) (ne : i ≠ q.1) : x.1 i = y.1 i :=
  recover (h.1.1.symm.trans h.2.1.1) ne

theorem mono (h : step q x y) (i : Fin 11) : (x.1 i).val ≤ (y.1 i).val := by
  by_cases e : i=q.1
  · subst i
    rcases h.2.2 with a|a
    · omega
    rw [a.1]; omega
  rw [fixed h e]; omega

theorem system (m : Nat) : System (step (m := m)) onLine := by
  constructor
  · intro q x h
    exact h.2.2.elim (Nat.lt_irrefl _) (fun a => Trade.valid.sys.irr a.2)
  · intro q x y z h g
    refine ⟨h.1,g.2.1,?_⟩
    have := mono h q.1
    have := mono g q.1
    rcases h.2.2 with a|a
    · exact .inl (by omega)
    rcases g.2.2 with b|b
    · exact .inl (by omega)
    exact .inr ⟨a.1.trans b.1,Trade.valid.sys.trans a.2 b.2⟩
  · exact fun h => ⟨h.1,h.2.1⟩
  intro q x y a b ne
  rcases Nat.lt_trichotomy (x.1 q.1).val (y.1 q.1).val with l|e|l
  · exact .inl ⟨a,b,.inl l⟩
  · have same : x.1 = y.1 := by
      funext j
      by_cases eq : j=q.1
      · subst j; exact Fin.ext e
      exact recover (a.1.symm.trans b.1) eq
    exact (Trade.valid.sys.total a.2 b.2 (fun t => ne (Prod.ext same t))).imp
      (fun g => ⟨a,b,.inr ⟨same,g⟩⟩) (fun g => ⟨b,a,.inr ⟨same.symm,g⟩⟩)
  exact .inr ⟨b,a,.inl l⟩

def before (i j : Fin 11) := i.val < j.val

theorem strict : Strict before := by
  exact ⟨fun _ => Nat.lt_irrefl _,fun _ _ _ => Nat.lt_trans,
    fun _ _ h => Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e))⟩

end Bridge.Clean.Hop.Box
