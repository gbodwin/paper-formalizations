import FixedStretch.Contraction
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {X : Type} [DecidableEq X] [Fintype X]

def Settled (f : ℕ) (H K : SimpleGraph X) (e : X × X) :=
  ∀ D : Fault X, Legal H .edge f D → (H.deleteEdges D.links).Adj e.1 e.2 →
    ∃ p : (K.deleteEdges D.links).Walk e.1 e.2, p.length ≤ 3

/- A shared list of middle steps. Load is measured against an unordered
link, so even a repeated or reversed edge is charged. -/
omit [Fintype X] in
theorem terminal {Y : Type} [DecidableEq Y] (T : Finset Y) (u v : Y → X)
    (a b : X) (f B : ℕ) (H K : SimpleGraph X)
    (path : ∀ y ∈ T, K.Adj a (u y) ∧ K.Adj (u y) (v y) ∧ K.Adj (v y) b)
    (load : ∀ e : Sym2 X, (T.filter fun y =>
      s(a,u y) = e ∨ s(u y,v y) = e ∨ s(v y,b) = e).card ≤ B)
    (many : f*B < T.card) : Settled f H K (a,b) := by
  intro D hd _
  let hit (e : Sym2 X) := T.filter fun y =>
    s(a,u y) = e ∨ s(u y,v y) = e ∨ s(v y,b) = e
  have hs : (D.links.biUnion hit).card ≤ f*B := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => load i)).trans (by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hd.2.1)
  obtain ⟨y,hy,he⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt many)
  obtain ⟨h₁,h₂,h₃⟩ := path y hy
  have hx (e : Sym2 X) (ha : s(a,u y) = e ∨ s(u y,v y) = e ∨ s(v y,b) = e) : e ∉ D.links :=
    fun hj => he (mem_biUnion.mpr ⟨e,hj,mem_filter.mpr ⟨hy,ha⟩⟩)
  exact ⟨.cons (deleteEdges_adj.mpr ⟨h₁,hx _ (.inl rfl)⟩)
    (.cons (deleteEdges_adj.mpr ⟨h₂,hx _ (.inr (.inl rfl))⟩)
      (.cons (deleteEdges_adj.mpr ⟨h₃,hx _ (.inr (.inr rfl))⟩) .nil)),by simp⟩

/-- The same local operation handles any residual set of ordered positions
and every input, including graphs with edges outside that set. -/
def Local (X : Type) [DecidableEq X] (f : ℕ) (φ : ℕ → ℕ) :=
  ∀ P : Finset (X × X), P.Nonempty →
    ∃ b : ℕ, ∃ (c : SimpleGraph X → Fin (2^b)) (rest : Fin (2^b) → Finset (X × X)),
    (∀ z, rest z ⊆ P ∧ (rest z).card < P.card ∧ b + φ (rest z).card ≤ φ P.card) ∧
    ∀ H K, c H = c K → ∀ e ∈ P, e ∉ rest (c H) → Settled f H K e

omit [Fintype X] in
theorem compose (f : ℕ) (φ : ℕ → ℕ) (h : Local X f φ) (P : Finset (X × X)) :
    ∃ c : SimpleGraph X → Fin (2^φ P.card),
      ∀ H K, c H = c K → ∀ e ∈ P, Settled f H K e := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases he : P.Nonempty
    · obtain ⟨b,c,rest,hc,ok⟩ := h P he
      have smaller (z) : rest z ⊂ P := ssubset_iff_of_subset (hc z).1 |>.mpr
        (exists_mem_notMem_of_card_lt_card (hc z).2.1)
      choose tail ht using fun z => ih (rest z) (smaller z)
      have hle (z) : φ (rest z).card ≤ φ P.card-b := by
        have := (hc z).2.2
        omega
      have hb : b ≤ φ P.card := by
        have := (hc ⟨0,by positivity⟩).2.2
        omega
      let pad (z : Fin (2^b)) (x : Fin (2^φ (rest z).card)) :=
        Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) (hle z)) x
      obtain ⟨out,ho⟩ := Rectangle.shrink (fun H => (c H,pad (c H) (tail (c H) H)))
        (b := φ P.card) (by simp only [Fintype.card_prod,Fintype.card_fin,← pow_add,
          Nat.add_sub_of_le hb,le_refl])
      refine ⟨out,?_⟩
      intro H K eq e hem
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (ho H K eq)
      by_cases hx : e ∈ rest (c H)
      · rw [← h₁] at h₂
        have hh := congrArg Fin.val h₂
        exact ht (c H) H K (Fin.ext hh) e hx
      exact ok H K h₁ e hem hx
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => ⟨0,by positivity⟩,by simp⟩

theorem all_graphs (f : ℕ) (φ : ℕ → ℕ) (h : Local X f φ) :
    Compress (⊤ : SimpleGraph X) 3 f (φ (Fintype.card X ^ 2)) := by
  have comp := compose f φ h univ
  have heq : (univ : Finset (X × X)).card = Fintype.card X ^ 2 := by rw [card_univ,Fintype.card_prod,sq]
  rw [heq] at comp
  obtain ⟨c,hc⟩ := comp
  let b := φ (Fintype.card X ^ 2)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^b)) ≤ Fintype.card (Fin b → Bool) by simp)
  let write := fun H => List.ofFn (g (c H))
  have ok : ∃ read : Decoder X, ∀ H ≤ (⊤ : SimpleGraph X), ∀ a z D, Legal H .edge f D →
      dist H unitW D a z ≤ read (write H) a z D ∧
      read (write H) a z D ≤ ((3:ℕ) : ℝ≥0∞)*dist H unitW D a z := by
    apply (decoder_iff 3 f write).mpr
    intro H _ K _ eq a z D hd' _
    have h' := comparison (H := H.deleteEdges D.links) (K := K.deleteEdges D.links)
      (fun {x y} => hc H K (g.injective (List.ofFn_injective eq)) (x,y) (mem_univ _) D hd') a z
    unfold dist
    rw [hd'.1]
    simpa using h'
  obtain ⟨read,hread⟩ := ok
  exact ⟨write,read,fun _ => by simp [write,b],hread⟩

def Uniform : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ f : ℕ, 1 ≤ f → ∀ b : ℕ → ℕ, Fits .edge 3 f b →
    ∀ N : ℕ, ∃ n ≥ N, f*n^3 ≤ C*(b n)^2

/-- The unresolved local premise is stated at arbitrary orders after fixing f.
For small n there is no condition. -/
def LocalBounds : Prop :=
  ∀ C : ℕ, 0 < C → ∃ f : ℕ, 1 ≤ f ∧ ∃ N : ℕ, ∃ Φ : ℕ → ℕ → ℕ,
    (∀ n ≥ N, C*(Φ n (n^2))^2 < f*n^3) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
      Local V f (Φ (Fintype.card V))

theorem reduction (h : LocalBounds) : ¬ Uniform := by
  rintro ⟨C,hC,hb⟩
  obtain ⟨f,hf,N,Φ,hcost,hlocal⟩ := h C hC
  let b (n : ℕ) := if N ≤ n then Φ n (n^2) else Rectangle.bits f n
  have fit : Fits .edge 3 f b := by
    intro V _ _
    unfold b
    split
    · rename_i hn
      obtain ⟨enc,read,hlen,hread⟩ := all_graphs f _ (hlocal V hn)
      exact ⟨enc,read,fun H => (hlen H).le,fun H => hread H le_top⟩
    exact Rectangle.fits f V
  obtain ⟨n,hn,hle⟩ := hb f hf b fit N
  rw [show b n = Φ n (n^2) by simp [b,hn]] at hle
  exact (hcost n hn).not_ge hle

end FixedStretch.Transfer
