import SelectorRun

open GraphRegularity GraphRegularity.PositiveSelector
namespace SelectorRun

variable {α : Type} {n k : ℕ}
section Total
variable {M : Type} [AddCommMonoid M]

def visit (f : α → Run M) : List α → Run M
  | [] => (0,1)
  | i::is =>
    let a := f i
    let t := visit f is
    (a.1+t.1,a.2+t.2+6)

theorem visit_eq (f : α → Run M) (g : α → M) (h : ∀ i, f i = (g i,k))
    (xs : List α) :
    visit f xs = ((xs.map g).sum,xs.length*(k+6)+1) := by
  induction xs with
  | nil => simp [visit]
  | cons i is ih =>
    simp only [visit,ih,h,List.map_cons,List.sum_cons,List.length_cons,Prod.mk.injEq,true_and]
    ring

def totalRun (f : Fin n → Run M) : Run M :=
  let l := ids n
  let t := visit f l.1
  (t.1,l.2+t.2+3)

def totalCost (n k : ℕ) := (5*n^2+1)+(n*(k+6)+1)+3

theorem totalRun_eq (f : Fin n → Run M) (g : Fin n → M) (h : ∀ i, f i = (g i,k)) :
    totalRun f = (∑ i, g i,totalCost n k) := by
  rw [totalRun,ids_eq]
  dsimp only
  rw [visit_eq f g h,← List.sum_toFinset g (List.nodup_finRange n),List.toFinset_finRange,
    List.length_finRange]
  rfl
end Total

variable (A : QMat n) (d : Fin n → ℕ)

/-- Each summand pays for two indexed threshold lookups, comparisons,
a Boolean conjunction, a matrix lookup and conditional selection. -/
def numeratorRun (C : Pair n) : Run ℚ :=
  totalRun fun i => totalRun fun j =>
    (if inside C (i,j) then A (i,j) else 0,12)

theorem numerator_eq (C : Pair n) :
    numeratorRun A C = (Search.num A C,totalCost n (totalCost n 12)) := by
  rw [Search.num,Fintype.sum_prod_type]
  apply totalRun_eq
  intro i
  apply totalRun_eq
  intro j
  rfl

def sideRun (x : V n → Bool) : Run ℕ :=
  totalRun fun i => (if x i then d i else 0,6)

theorem side_eq (x : V n → Bool) :
    sideRun d x = (volN d x,totalCost n 6) := by
  apply totalRun_eq
  intro i
  rfl

def totalWeight : Run ℕ := totalRun fun i => (d i,1)

theorem weight_eq : totalWeight d = (W d,totalCost n 1) := by
  apply totalRun_eq
  intro i
  rfl

/-- Return denominator and rational key together. Division is Lean's
totalized rational division. Denominator zero gives key zero and the
comparison explicitly rejects that candidate. Share the numerator. -/
def score (C : Pair n) : Run (ℚ × ℚ) :=
  let x := numeratorRun A C
  let l := sideRun d C.1
  let r := sideRun d C.2
  let den := (l.1:ℚ)*r.1
  ((den,x.1*|x.1|/den),x.2+l.2+r.2+16)

def scoreCost (n : ℕ) := totalCost n (totalCost n 12) + totalCost n 6 + totalCost n 6 + 16

theorem score_eq (C : Pair n) :
    score A d C = ((Search.den (costsQ d) C,Search.key (Search.num A) (costsQ d) C),scoreCost n) := by
  simp only [score,numerator_eq,side_eq,Search.key,den_eq,scoreCost]

/-- Right fold, keeping the incumbent key. A strict comparison retains
the later candidate on ties, including ties with the initial rectangle. -/
def scan (init : Pair n) : List (Pair n) → Run (Pair n × ℚ)
  | [] =>
    let z := score A d init
    ((init,z.1.2),z.2+4)
  | C::cs =>
    let t := scan init cs
    let z := score A d C
    (if 0 < z.1.1 ∧ t.1.2 < z.1.2 then (C,z.1.2) else t.1,t.2+z.2+12)

def scanCost (n k : ℕ) := scoreCost n+4+k*(scoreCost n+12)

theorem scan_eq (init : Pair n) (cs : List (Pair n)) :
    let D := Search.scan (Search.num A) (costsQ d) init cs
    scan A d init cs = ((D,Search.key (Search.num A) (costsQ d) D),scanCost n cs.length) := by
  induction cs with
  | nil => simp [scan,score_eq,Search.scan,scanCost]
  | cons C cs ih =>
    dsimp only at ih ⊢
    simp only [scan,ih,score_eq,Search.scan,scanCost,List.length_cons,add_mul,one_mul]
    split <;> simp only [Prod.mk.injEq,true_and] <;> omega

end SelectorRun
