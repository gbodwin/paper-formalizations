import VFTEmulators.LazySource
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f b d : ℕ}
local notation "N" => Fintype.card V

def tabTicks (n len i : ℕ) :=
  let s := n*(n*2)
  let visit := 128*(1+len+s+n)
  (1+s+i*(1+s*(1+n))+n)*visit

def prefixTicks (n k : ℕ) := 128*(1+bits n k+depth n k+k+n*n*k)
def perGroup (n k : ℕ) := tabTicks n (n*n) k + prefixTicks n k
def upkeep (n : ℕ) := 256*(1+n*n)^2
def perEdge (n k w : ℕ) := upkeep n + Finder.workPoly n + n*n*k*(perGroup n k+w)
def scanWork (n k w : ℕ) := 1+n*n*perEdge n k w

abbrev Query (V : Type) (k : ℕ) := Group V k → History V → Bool × ℕ
def answers (A : Query V k) : Ask V k := fun g h => (A g h).1

def meter (X : Input V) (f : ℕ) (A : Query V k) (s : State V) (e : Sym2 V) :=
  let test := Finder.capped (light X e) s.2 (orientation e).1 (orientation e).2 k f
  let base := upkeep N + test.2
  if test.1 then
    let h := s.1 ++ [e]
    let calls := fun p : (V × V) × Fin k => A (e,p) h
    let picked := links fun x y => ∃ i, (calls ((x,y),i)).1 = false
    let spend := ∑ p : (V × V) × Fin k, (tabTicks N h.length p.2.val + (calls p).2)
    ((h,insert e s.2 ∪ picked),base+spend)
  else (s,base)

def repeatScan (X : Input V) (f : ℕ) (A : Query V k) :
    History V → State V → State V × ℕ
  | [],s => (s,1)
  | e::l,s =>
    let a := meter X f A s e
    let z := repeatScan X f A l a.1
    (z.1,a.2+z.2)

def charge (X : Input V) (f : ℕ) (A : Query V k) := repeatScan X f A X.order ([],∅)

theorem meter_ok (X : Input V) (f : ℕ) (A : Query V k) (w : ℕ)
    (le : ∀ g h, (A g h).2 ≤ prefixTicks N k + w)
    (s : State V) (e : Sym2 V) (sz : s.1.length+1 ≤ N*N) :
    let z := meter X f A s e
    z.1 = act X f (answers A) s e ∧ z.1.1.length ≤ s.1.length+1 ∧ z.2 ≤ perEdge N k w := by
  have gate := Finder.time (light X e) s.2 (orientation e).1 (orientation e).2 k f
  let h := s.1++[e]
  have len : h.length ≤ N*N := by simpa [h] using sz
  simp only [meter,act,perEdge]
  split
  · refine ⟨rfl,by simp, Nat.add_le_add (Nat.add_le_add_left gate _) ?_⟩
    have one (p : (V × V) × Fin k) :
        tabTicks N h.length p.2.val + (A (e,p) h).2 ≤ perGroup N k + w := by
      unfold perGroup
      rw [add_assoc]
      apply Nat.add_le_add _ (le ..)
      have step := p.2.isLt.le
      unfold tabTicks
      dsimp only
      gcongr
    have total := sum_le_sum (s := univ) fun p _ => one p
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
      smul_eq_mul] at total
    exact total
  exact ⟨rfl,Nat.le_succ _,(Nat.add_le_add_left gate _).trans (Nat.le_add_right ..)⟩

theorem charge_ok (X : Input V) (f : ℕ) (A : Query V k) (w : ℕ)
    (le : ∀ g h, (A g h).2 ≤ prefixTicks N k + w) :
    (charge X f A).1.2 = scan X f (answers A) ∧ (charge X f A).2 ≤ scanWork N k w := by
  have aux (l : History V) (s : State V) (sz : s.1.length + l.length ≤ N*N) :
      (repeatScan X f A l s).1 = l.foldl (act X f (answers A)) s ∧
      (repeatScan X f A l s).2 ≤ 1+l.length*perEdge N k w := by
    induction l generalizing s with
    | nil => simp [repeatScan]
    | cons e l ih =>
      rw [List.length_cons] at sz
      obtain ⟨eq,inc,step⟩ := meter_ok X f A w le s e (by omega)
      obtain ⟨same,cost⟩ := ih (meter X f A s e).1 (by omega)
      rw [repeatScan,List.foldl_cons,List.length_cons,Nat.succ_mul l.length]
      exact ⟨by rw [same,eq],by dsimp only;omega⟩
  have len : X.order.length ≤ N*N := by simpa [Input.order,schedule] using Dual.graph_order X.G
  obtain ⟨eq,work⟩ := aux X.order ([],∅) (by simpa using len)
  exact ⟨congrArg Prod.snd eq,work.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)⟩
end
end VFTEmulators.Stream
