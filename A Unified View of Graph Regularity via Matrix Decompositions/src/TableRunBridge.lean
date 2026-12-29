import TableRunTree
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic Algorithmic Algorithmic.Fast Algorithmic.Arithmetic
variable {V : Type} [Fintype V] [DecidableEq V]

structure Data (V : Type) where
  len : ℕ
  w : V → ℚ
  masks : Fin len → Cut V

def Fits : Option (Output V) → Option (Data V) → Prop
  | none, none => True
  | some D, some Z => ∃ w : V → ℚ, (∀ i, (w i:ℝ) = D.e i) ∧ Z = ⟨D.len,w,D.mask⟩
  | _,_ => False

def execute (v : V) (xs : List V) (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool) :
    Option (Data V) → Finset V × ℕ
  | none => scan B ok b (allSides xs)
  | some Z =>
    let t := make v xs
    solve B ok b Z.w Z.masks (1+2*Z.len*depth t) t

variable {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ : ℕ}

omit [DecidableEq V] in
theorem fits [Nonempty V] (ha : RatVec A) (ht : τ ∈ R) (hp : 0 < τ) :
    ∃ Z, Fits (initial A τ Q κ) Z := by
  cases h : initial A τ Q κ with
  | none => exact ⟨none,trivial⟩
  | some D =>
    obtain ⟨w,hw,_⟩ := DPTime.rational_codes ha ht hp h
    exact ⟨some ⟨D.len,w,D.mask⟩,w,hw,rfl⟩

variable (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
variable {B : V × V → ℚ} {Z : Option (Data V)}
include hn hu

theorem execute_bound [Nonempty V] {c q : ℕ} (hp : 0 < τ)
    (fit : Fits (initial A τ Q κ) Z) (cap : Fast.Cap (initial A τ Q κ) c q)
    (ok : ℕ → Bool) (b : Bool) :
    (execute v xs B ok b Z).2 ≤
      DPTime.bound (Fintype.card V) c q 0 0 (each (Fintype.card V)) := by
  have fr := fast_record A τ Q κ hp
  cases h : initial A τ Q κ <;> rw [h] at fr fit cap
  · cases Z with
    | some Z => contradiction
    | none =>
      let n := Fintype.card V
      have sub : (univ : Finset (Finset V)).card ≤ 2^(c*q^2) := cap.2
      have sz := List.toFinset_card_of_nodup hn
      rw [hu,card_univ] at sz
      have l : (allSides xs).length ≤ 2^(c*q^2) := by
        simpa only [all_length,card_univ,Fintype.card_finset,sz] using sub
      have cl : c*q^2 ≤ 4*Fast.exponent c q := by
        unfold Fast.exponent
        rw [Nat.mul_add _ (1 + _) _,Nat.mul_add _ 1 _,Nat.mul_one]
        omega
      have g : 2^(c*q^2) ≤ DPTime.schedule n c q 0 := by
        have u : 2^(c*q^2) ≤ 2^(4*Fast.exponent c q) + DPTime.poly n 0 + 2 :=
          ((Nat.pow_le_pow_right (by decide) cl).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
        have pos : 0 < n := Fintype.card_pos
        exact (u.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
          (Nat.le_mul_of_pos_left _ (by positivity))
      have pc : 2 * oneScore n b + 1 ≤ each n := by
        unfold each oneScore
        split <;> omega
      let f : Ratio.Solver V := fun _ _ => (scan B ok b (allSides xs)).1
      have z := DPTime.composition (R := (f,DPTime.schedule n c q 0))
        (n := n) (c := c) (q := q) (d := 0) le_rfl 0 (each n)
      rw [DPTime.cost,zero_add,mul_comm] at z
      exact ((scan_cost B ok b _).trans (Nat.mul_le_mul (l.trans g) pc)).trans z
  · rename_i D
    cases Z with
    | none => contradiction
    | some Z =>
      obtain ⟨w,_,rfl⟩ := fit
      obtain ⟨ht,eq,hh⟩ := make_ok v xs hn hu
      rw [execute]
      dsimp only
      rw [depth_eq]
      exact solve_bound w D.mask B ok b cap.1 fr.2.1 cap.2.1 _ ht eq hh

theorem execute_correct [Nonempty V] (ha : ∀ p, (B p:ℝ) = A p)
    (hp : 0 < τ) (hq : Oracle.Guarantee Q κ) (fit : Fits (initial A τ Q κ) Z)
    (ok : ℕ → Bool) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := (execute v xs B ok b Z).1
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + (4*κ+1)*τ := by
  have fr := fast_record A τ Q κ hp
  cases h : initial A τ Q κ <;> rw [h] at fr fit
  · cases Z with
    | some Z => contradiction
    | none =>
      have hit := scan_ok B ok b _ S (all_mem xs S (hu.symm ▸ subset_univ _)) hs
      have e := Rat.cast_le (K := ℝ) |>.mpr hit.2
      rw [DPTime.score_transfer ha,DPTime.score_transfer ha] at e
      exact ⟨hit.1,e.trans (le_add_of_nonneg_right (by positivity))⟩
  · rename_i D
    cases Z with
    | none => contradiction
    | some Z =>
      obtain ⟨w,hw,rfl⟩ := fit
      obtain ⟨ht,eq,_⟩ := make_ok v xs hn hu
      have good := Quad.output A hp hq
      have same : D = Quad.decompose Q κ A τ := fr.1
      rw [← same] at good
      have hc (i : Fin D.len) : |D.coef i| * (part D.e D.mask univ (i,true) *
          part D.e D.mask univ (i,false)) ≤ τ := by
        rw [← mul_assoc]
        exact fr.2.2 i
      let t := make v xs
      let d := 1+2*D.len*height t
      have prec : 2 * D.len * (height t:ℝ) * τ ≤ d * τ := by
        unfold d
        push_cast
        linarith only [hp]
      have ans := optimize B ok b ha w hw good.1 t ht eq D.mask D.coef D.F (fun _ => rfl)
        (by unfold d; omega : 0 < d) prec hc good.2.2.2.2.1 S hs
      rw [show 2*((κ:ℝ)*(2*τ))+τ = (4*κ+1)*τ by ring] at ans
      rw [execute]
      dsimp only
      rw [depth_eq]
      exact ans

end GraphRegularity.TableRun
