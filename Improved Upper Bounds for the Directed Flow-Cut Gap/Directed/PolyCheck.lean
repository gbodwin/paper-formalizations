import Directed.PolyWords
namespace Directed.Poly
open Height Maker
variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → J → ℚ} {b : I → ℚ} {d x : J → ℚ} {y : I → ℚ} {n e m : ℕ}

def readX (p : Packet J n e) (j : J) := readQ (p.1 j)

def check (A : I → J → ℚ) (b : I → ℚ) (d : J → ℚ) (l : I ↪ Word (n+1))
    (p : Packet J n e) : Bool :=
  let f := readX p
  let g := readY l p.2
  decide (LP.Primal A b f ∧ LP.Dual A d g ∧ dot d f = dot b g)

theorem sound {l : I ↪ Word (n+1)} {p : Packet J n e} (h : check A b d l p = true) :
    LP.Primal A b (readX p) ∧ LP.Dual A d (readY l p.2) ∧
      (∀ u, LP.Primal A b u → dot d u ≤ dot d (readX p)) ∧
      (∀ v, LP.Dual A d v → dot b (readY l p.2) ≤ dot b v) := by
  simp only [check,decide_eq_true_eq] at h
  obtain ⟨a,c,r⟩ := h
  exact ⟨a,c,fun _ hu => (LP.weak hu c).trans_eq r.symm,fun _ hv => r.symm.trans_le (LP.weak a hv)⟩

theorem complete [DecidableEq I] [LinearOrder J]
    (hx : LP.Primal A b x) (hy : LP.Dual A d y)
    (ha : ∀ i j, UnitEntry (A i j)) (hb : ∀ i, Small m (b i)) (hd : ∀ j, Small m (d j))
    (l : I ↪ Word (Fintype.card J+1)) :
    let n := Fintype.card J
    ∃ p : Packet J n (radius (n+1) m), check A b d l p = true ∧
      readX p = Maker.solve A b d x y ∧ (supp (readY l p.2)).card ≤ n := by
  intro n
  obtain ⟨a,h,v,q,eq,c,sz⟩ := solved hx hy ha hb hd
  choose f hf using fun j => encodable (h j) (a.1 j)
  obtain ⟨g,hg⟩ := encode_dual l sz
    (fun i => grid_small (c.grid i) (le_refl _)) q.1
  let p : Packet J n (radius (n+1) m) := (f,g)
  have ex : readX p = Maker.solve A b d x y := funext hf
  have ey : readY l p.2 = v := hg
  refine ⟨p,?_,ex,by rw [ey]; exact sz⟩
  simp only [check,decide_eq_true_eq,ex,ey]
  exact ⟨a,q,eq⟩

theorem label_exists (I : Type) [Fintype I] (h : Fintype.card I ≤ n+2^n) :
    Nonempty (I ↪ Word (n+1)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin,pow_succ,mul_two]
  exact h.trans (Nat.add_le_add_right Nat.lt_two_pow_self.le _)
end Directed.Poly
