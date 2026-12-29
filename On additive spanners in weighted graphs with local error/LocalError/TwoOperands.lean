import LocalError.TwoRun
namespace LocalError.TwoDP
open SimpleGraph Finset Ordered DP
variable {n b : ℕ} {L : Table n}

/-- Numeric operands of a demand or tree key, including any intermediate sum. -/
def Operand (L : Table n) {s t : Fin n} (p : (graph L).Walk s t) (x : ℚ) :=
  x = Ordered.top (weight L) p ∨
    ∃ l : List ℚ, l.Sublist (p.edges.map (weight L)) ∧ x = l.sum

def offered (L : Table n) (h : ℕ) (s t : Fin n) (p : (graph L).Walk s t) : Prop :=
  let vs := List.finRange n
  p ∈ options univ vs (LocalError.Pairwise.peakSweep (graph L) vs (weight L) univ t 0 h).rows s 0 ∨
  p ∈ options univ vs (DP.sweep (graph L) vs (weight L) univ t 0 h).rows s 0

theorem operand_size (hw : ∀ x ∈ L, Fits b x.2) {h : ℕ} (hh : h+1 ≤ n-1)
    {s t : Fin n} {p : (graph L).Walk s t} (hp : offered L h s t p)
    {x : ℚ} (hx : Operand L p x) : Fits ((b+1)*(n-1)) x := by
  have hn : b ≤ (b+1)*(n-1) := by
    have hu := Nat.mul_le_mul_left (b+1) (show 1 ≤ n-1 by omega)
    omega
  rcases hx with rfl|⟨l,hl,rfl⟩
  · exact (top_bound (weight_bound L hw) p).mono hn
  have aux {B : Type} [LinearOrder B] (rank : (v : Fin n) → (graph L).Walk v t → B)
      (hm : p ∈ options univ (List.finRange n)
        (TwoDP.sweep (List.finRange n) rank h).rows s 0) :
      Fits ((b+1)*(n-1)) l.sum := by
    have hg := operands List.mem_finRange (weight_bound L hw) rank h
      (by simpa using hh) p hm
    simpa using hg.2.2 l hl
  rcases hp with hm|hm
  · apply aux (fun _ => LocalError.Pairwise.key (weight L))
    rw [peak_rows]
    exact hm
  apply aux (fun _ => DP.score (weight L))
  rw [hop_rows]
  exact hm

theorem compare_size (hw : ∀ x ∈ L, Fits b x.2) {h : ℕ} (hh : h+1 ≤ n-1)
    {s t : Fin n} {p q : (graph L).Walk s t} (hp : offered L h s t p)
    (hq : offered L h s t q) {x y : ℚ} (hx : Operand L p x) (hy : Operand L q y) :
    let a := (b+1)*(n-1)
    0 ≤ x.num*y.den ∧ x.num*y.den ≤ (2:ℤ)^(2*a) ∧
      0 ≤ y.num*x.den ∧ y.num*x.den ≤ (2:ℤ)^(2*a) := by
  intro a
  have u := operand_size hw hh hp hx
  have v := operand_size hw hh hq hy
  rw [two_mul]
  exact ⟨(u.cross v).1,(u.cross v).2,v.cross u⟩

/-- Sum of neighbor positions for the demand and root columns in a result. -/
theorem volume_eq (L : Table n) (o : Result (Fin n)) :
    let vs := List.finRange n
    let w := weight L
    volume n o =
      (∑ t ∈ o.targets, (LocalError.Pairwise.peakSweep (graph L) vs w univ t 0 (n-1)).slots) +
      (∑ t ∈ o.centers, (DP.sweep (graph L) vs w univ t 0 (n-1)).slots) := by
  simp [volume,LocalError.Pairwise.peakSweep_charge,sweep_charge,scans,Nat.add_mul]

end LocalError.TwoDP
