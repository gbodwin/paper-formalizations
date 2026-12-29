import Mirror.Spacing
namespace PolynomialVFT.Mirror
open Generate.Field

def candidate (p i : ℕ) := (p^(2*i)+3)/2
def scale (p K : ℕ) := 4*p^(2*K)
variable {p i j b K D M N : ℕ}

theorem form (hp : p.Prime) (h : 3 ≤ p) (i : ℕ) :
    2*candidate p i = p^(2*i)+3 ∧ ∃ m, candidate p i = 4*m+2 := by
  have ht (a : ℕ) : ∃ u : ℕ, p^(2*a) = 8*u+1 := by
    induction a with
    | zero => exact ⟨0,by simp⟩
    | succ a ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := residue hp h
      refine ⟨8*u*v+u+v,?_⟩
      rw [Nat.mul_succ,pow_add,hu,hv]
      ring
  obtain ⟨u,hu⟩ := ht i
  unfold candidate
  exact ⟨by omega,u,by omega⟩

theorem unique_index (hp : p.Prime) (hk : K < p) (hb : 2 ≤ b) (hbk : b ≤ K)
    (hd : scale p K < D) (hi : 2*scale p K < candidate p i)
    (hi' : 2*K^scale p K < candidate p i) (hj' : 2*K^scale p K < candidate p j)
    (hij : i < j) (hg : j-i ≤ K)
    (hu : Prior b (candidate p i) D) (hv : Prior b (candidate p j) D) : False := by
  let A := p^(2*(j-i))
  have ha : 2 ≤ A := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have hm : 4*A ≤ scale p K :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hp.pos (by omega))
  obtain ⟨e,he,h1⟩ := narrow hb hbk (by omega) hd hi' hu
  obtain ⟨f,hf,h2⟩ := narrow hb hbk (by omega) hd hj' hv
  have heq : 2*candidate p j + 3*A = 2*A*candidate p i + 3 := by
    have hh : p^(2*j) = A*p^(2*i) := by
      unfold A
      rw [← pow_add,show 2*(j-i)+2*i=2*j by omega]
    rw [(form hp (by omega) j).1,hh]
    nlinarith only [congrArg (A*·) (form hp (by omega) i).1]
  obtain ⟨h3,h4⟩ := close ha hm hi heq he h1 hf h2
  exact separated hp hb (by omega) rfl hij h3 h4

theorem outside (hp : p.Prime) (ht : 17 ≤ p) (hk : K < p) (hd : scale p K < D)
    (N : ℕ) :
    ∃ i, 1 ≤ i ∧ N < candidate p i ∧
      ∀ b, 2 ≤ b → b ≤ K → ¬Prior b (candidate p i) D := by
  let m := 2*(N + 2*scale p K + 2*K^scale p K)+2
  let idx (x : Fin (K+1)) := m+x.val
  have hs (x : Fin (K+1)) : 1 ≤ idx x ∧ N < candidate p (idx x) ∧
      2*scale p K < candidate p (idx x) ∧ 2*K^scale p K < candidate p (idx x) := by
    have h1 := (Nat.lt_two_pow_self (n:=2*idx x)).trans_le (Nat.pow_le_pow_left hp.two_le _)
    have h2 := (form hp (by omega) (idx x)).1
    have h3 : 2*(N + 2*scale p K + 2*K^scale p K)+2 ≤ idx x := Nat.le_add_right _ _
    omega
  by_contra! h
  choose b hb hb' hb'' using fun x => h (idx x) (hs x).1 (hs x).2.1
  let F (x : Fin (K+1)) : Fin K := ⟨b x - 1,by have := hb x;have := hb' x;omega⟩
  have hne (x y : Fin (K+1)) (hlt : x.val < y.val) (he : F x = F y) : False := by
    have he' : b x-1=b y-1 := congrArg Fin.val he
    have hbe : b x=b y := by have := hb x;have := hb y;omega
    exact unique_index hp hk (hb x) (hb' x) hd (hs x).2.2.1 (hs x).2.2.2 (hs y).2.2.2
      (by unfold idx;omega) (by unfold idx;omega) (hb'' x) (by rw [hbe];exact hb'' y)
  have inj : Function.Injective F := by
    intro x y he
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact (hne x y h he).elim
    · exact Fin.ext h
    · exact (hne y x h he.symm).elim
  have := Fintype.card_le_of_injective F inj
  simp at this

end PolynomialVFT.Mirror
