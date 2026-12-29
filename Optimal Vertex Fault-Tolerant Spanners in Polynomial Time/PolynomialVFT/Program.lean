import PolynomialVFT.Integrated

namespace PolynomialVFT.Separate

inductive Kernel where
  | low
  | poly (p r a b c e : ℕ)

def Kernel.run (L d q x : ℕ) : Kernel → ℕ × ℕ
  | .low => (x%q,1)
  | .poly p r a b c e => evaluateKey p r q L d a b c e x

def Kernel.small (L d q B : ℕ) : Kernel → Prop
  | .low => True
  | .poly p r a b c e => p ≤ 8*q*(4*B)*L ∧ r ≤ 16*q*(4*B)*d ∧
    a < p ∧ b < r ∧ c < r ∧ e < r

inductive Code where
  | plain (k : Kernel)
  | marked (k : Kernel) (b : ℕ) (m : ℕ) (word : Vector ℕ m)
  | rotated (k : Kernel) (b t m : ℕ) (word : Vector ℕ m)

def Code.small (L d q B M : ℕ) : Code → Prop
  | .plain k => k.small L d q B
  | .marked k b m w => k.small L d q B ∧ b < q ∧ m ≤ Nat.log 2 M ∧ ∀ i : Fin m, w[i.val] < q
  | .rotated k b t m w => k.small L d q B ∧ b < q ∧ 0 < t ∧ t ≤ q ∧
    m ≤ 40 ∧ ∀ i : Fin m, w[i.val] < t

/-- The shared dimensions L and d are supplied once. Charges cover vector
reads, index comparisons and arithmetic, with an upper charge of ten
additional units for either kind of output encoding. -/
def Code.run (L d q x : ℕ) : Code → ℕ × ℕ
  | .plain k => k.run L d q x
  | .marked k b m w =>
    let z := k.run L d q x
    let y := if h : x/q < m then w[x/q] + x else b + z.1
    (y%q,z.2+10)
  | .rotated k b t m w =>
    let z := k.run L d q x
    let y := (z.1+b)%q
    let u := y/t
    let v := if h : u < m then t*u+(y+w[u])%t else y
    (v,z.2+10)

theorem kernel_length (L q x : ℕ) (k : Kernel) :
    (k.run L (stages L) q x).2 ≤ 10*L+17 := by
  cases k with
  | low => simp [Kernel.run]
  | poly =>
    rw [Kernel.run,eval_ops]
    unfold stages
    have := Nat.log_le_self 2 L
    omega

theorem program_length (L q x : ℕ) (p : Code) :
    (p.run L (stages L) q x).2 ≤ 10*L+27 := by
  cases p with
  | plain k => exact (kernel_length L q x k).trans (by omega)
  | marked k | rotated k =>
    have := kernel_length L q x k
    simp only [Code.run]
    omega

variable {V : Type} [Fintype V] {q : ℕ}

def Base (rank : V ≃ Fin (Fintype.card V)) (B : ℕ) (h : V → ZMod q) :=
  ∃ k : Kernel, k.small (depth V) (stages (depth V)) q B ∧ ∀ x,
    ((k.run (depth V) (stages (depth V)) q (rank x).val).1 : ZMod q) = h x

def Quick (rank : V ≃ Fin (Fintype.card V)) (B M : ℕ) (h : V → ZMod q) :=
  ∃ c : Code, c.small (depth V) (stages (depth V)) q B M ∧ ∀ x,
    ((c.run (depth V) (stages (depth V)) q (rank x).val).1 : ZMod q) = h x ∧
    (c.run (depth V) (stages (depth V)) q (rank x).val).2 ≤ 10*depth V+27

theorem simple (rank : V ≃ Fin (Fintype.card V)) (B : ℕ) :
    Base rank B (fun x => ((rank x).val : ZMod q)) :=
  ⟨.low,True.intro,fun x => by simp [Kernel.run]⟩

theorem plain {rank : V ≃ Fin (Fintype.card V)} {B M : ℕ} {h : V → ZMod q}
    (hb : Base rank B h) : Quick rank B M h := by
  obtain ⟨k,hk,he⟩ := hb
  exact ⟨.plain k,hk,fun x => ⟨he x,program_length _ _ _ _⟩⟩
end PolynomialVFT.Separate
