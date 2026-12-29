import TableRunCover
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic DPTime
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def oneScore (n : ℕ) (b : Bool) := n*n + (if b then 0 else 1)
variable (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool)

/-- Preserve a feasible incumbent on ties. The two scores are computed
only on the branch where both sides pass the cardinality test. -/
def pick (X Y : Finset V) : Finset V × ℕ :=
  if ok X.card then
    if ok Y.card then
      (if qScore B X b ≤ qScore B Y b then Y else X,
        2*oneScore (Fintype.card V) b + 1)
    else (X,0)
  else (Y,0)

def scan : List (Finset V) → Finset V × ℕ
  | [] => (∅,0)
  | X::Xs =>
    let t := scan Xs
    let z := pick B ok b X t.1
    (z.1,t.2+z.2)

theorem scan_cost (Xs : List (Finset V)) :
    (scan B ok b Xs).2 ≤ Xs.length * (2*oneScore (Fintype.card V) b + 1) := by
  induction Xs with
  | nil => simp [scan]
  | cons X Xs ih =>
    rw [scan,List.length_cons,Nat.succ_mul]
    dsimp only
    apply Nat.add_le_add ih
    unfold pick
    split_ifs <;> simp

theorem scan_ok (Xs : List (Finset V)) (S : Finset V) (hs : S ∈ Xs) (ho : ok S.card) :
    let T := (scan B ok b Xs).1
    ok T.card ∧ qScore B S b ≤ qScore B T b := by
  induction Xs with
  | nil => contradiction
  | cons X Xs ih =>
    let Y := (scan B ok b Xs).1
    change ok (pick B ok b X Y).1.card ∧ qScore B S b ≤ qScore B (pick B ok b X Y).1 b
    rcases List.mem_cons.mp hs with e|h
    · subst X
      unfold pick
      rw [ite_eq_left ho]
      split_ifs <;> simp_all
    · have prev : ok Y.card ∧ qScore B S b ≤ qScore B Y b := ih h
      unfold pick
      split
      · rename_i hx
        rw [ite_eq_left prev.1]
        split
        · exact prev
        · rename_i hg
          exact ⟨hx,prev.2.trans (le_of_not_ge hg)⟩
      · exact prev

def solve (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ) (t : Dynamic.Tree V) :=
  let pool := build w C d t
  let choice := scan B ok b pool.1
  (choice.1,pool.2+choice.2)

theorem optimize {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p)
    (w : V → ℚ) {e : V → ℝ} (hw : ∀ i, (w i:ℝ) = e i) (hd : ∀ i, 0 < e i)
    (t : Dynamic.Tree V) (hv : Valid t) (hu : nodes t = univ)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {τ E W : ℝ}
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    {D : ℕ} (hD : 0 < D) (prec : 2 * r * (height t : ℝ) * W ≤ D * τ)
    (hc : ∀ i, |c i| * (part e C univ (i,true) * part e C univ (i,false)) ≤ W)
    (herr : ∀ S, |rect (A - full e H) S| ≤ E)
    (S : Finset V) (hs : ok S.card) :
    let T := (solve B ok b w C D t).1
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + (2 * E + τ) := by
  intro T
  obtain ⟨R,hR,hc',hnear⟩ := close w hw hd t hv hu C c H he hD prec hc S
  have h : ok T.card ∧ qScore B R b ≤ qScore B T b := scan_ok B ok b _ R hR (hc'.symm ▸ hs)
  have op := Rat.cast_le (K := ℝ) |>.mpr h.2
  rw [score_transfer ha,score_transfer ha] at op
  have hh (X : Finset V) : |Dynamic.score A X - Dynamic.score (full e H) X| ≤ E := by
    unfold Dynamic.score
    rw [← rect_sub]
    exact herr _
  have hg : signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A R) + (2*E+τ) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hh S)
    obtain ⟨h3,h4⟩ := abs_le.mp (hh R)
    obtain ⟨h5,h6⟩ := abs_le.mp hnear
    unfold signed
    split <;> linarith
  exact ⟨h.1,hg.trans (add_le_add_left op _)⟩

end GraphRegularity.TableRun
