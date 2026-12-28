import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-! A signed version of isolation for Corollary 22. Uniform random choices
are counted by their exact numbers of assignments. -/
namespace RestorableShortestPaths.Isolation

abbrev Digit := Fin 3
abbrev Vector (m : ℕ) := Fin m → Digit
def coeff (d : Digit) : ℤ := (d.val : ℤ) - 1

private def low (k : Fin 3) : Digit := if k = 2 then 1 else 0
private def high (k : Fin 3) : Digit := if k = 0 then 1 else 2

variable {m R : ℕ}

def score (encode : Fin R → ℤ) (a : Fin m → Fin R) (p : Vector m) : ℤ :=
  ∑ i, coeff (p i) * encode (a i)

def Minimum (A : Set (Vector m)) (encode : Fin R → ℤ) (a : Fin m → Fin R) (p : Vector m) :=
  p ∈ A ∧ ∀ q ∈ A, score encode a p ≤ score encode a q

def Tied (A : Set (Vector m)) (encode : Fin R → ℤ) (a : Fin m → Fin R) :=
  ∃ p q, Minimum A encode a p ∧ Minimum A encode a q ∧ p ≠ q

private def Cross (A : Set (Vector (m+1))) (encode : Fin R → ℤ)
    (a : Fin (m+1) → Fin R) (i : Fin (m+1)) (k : Fin 3) :=
  ∃ p q, Minimum A encode a p ∧ Minimum A encode a q ∧ p i = low k ∧ q i = high k

private theorem tied_cross {A : Set (Vector (m+1))} {enc : Fin R → ℤ} {a}
    (ht : Tied A enc a) : ∃ i k, Cross A enc a i k := by
  obtain ⟨p,q,hp,hq,hne⟩ := ht
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by simpa [funext_iff] using hne
  have pairs := (by decide : ∀ x y : Digit, x ≠ y →
    ∃ k, (x = low k ∧ y = high k) ∨ (y = low k ∧ x = high k)) (p i) (q i) hi
  obtain ⟨k, h | h⟩ := pairs
  · exact ⟨i,k,p,q,hp,hq,h⟩
  · exact ⟨i,k,q,p,hq,hp,h⟩

private def rest (enc : Fin R → ℤ) (i : Fin (m+1)) (u : Fin m → Fin R)
    (p : Vector (m+1)) : ℤ := ∑ j, coeff (p (i.succAbove j)) * enc (u j)

private theorem score_line (enc : Fin R → ℤ) (i : Fin (m+1)) (u : Fin m → Fin R)
    (x : Fin R) (p : Vector (m+1)) :
    score enc (i.insertNth (α := fun _ => Fin R) x u) p = coeff (p i) * enc x + rest enc i u p := by
  unfold score
  rw [Fin.sum_univ_succAbove _ i]
  simp [rest]

private theorem root_unique {A : Set (Vector (m+1))} {enc : Fin R → ℤ}
    (hinj : Function.Injective enc) (i : Fin (m+1)) (u : Fin m → Fin R) (k : Fin 3)
    {x y : Fin R} (hx : Cross A enc (i.insertNth (α := fun _ => Fin R) x u) i k)
    (hy : Cross A enc (i.insertNth (α := fun _ => Fin R) y u) i k) : x = y := by
  obtain ⟨p,q,hp,hq,ep,eq⟩ := hx
  obtain ⟨p',q',hp',hq',ep',eq'⟩ := hy
  have h₁ := hp.2 p' hp'.1
  have h₂ := hp'.2 p hp.1
  have h₃ := hq.2 q' hq'.1
  have h₄ := hq'.2 q hq.1
  have hx := le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)
  have hy := le_antisymm (hp'.2 q' hq'.1) (hq'.2 p' hp'.1)
  simp only [score_line,ep,eq,ep',eq',add_le_add_iff_left] at h₁ h₂ h₃ h₄ hx hy
  rw [le_antisymm h₁ h₂, le_antisymm h₃ h₄] at hx
  apply hinj
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
  rcases hk with rfl | rfl | rfl <;> norm_num [low, high, coeff] at hx hy <;> omega

private theorem count_crossings {K : Type*} [Fintype K] (decode : K → Fin 3)
    (A : Set (Vector (m+1))) (enc : Fin R → ℤ) (hinj : Function.Injective enc)
    (crossing : ∀ a, Tied A enc a → ∃ i k, Cross A enc a i (decode k))
    [DecidablePred (Tied A enc)] :
    (Finset.univ.filter (Tied A enc)).card ≤ Fintype.card K * (m+1) * R^m := by
  classical
  let Bad := {a : Fin (m+1) → Fin R // Tied A enc a}
  have locate (a : Bad) := crossing a.val a.property
  let index (a : Bad) := (locate a).choose
  let pair (a : Bad) := (locate a).choose_spec.choose
  have witness (a : Bad) : Cross A enc a.val (index a) (decode (pair a)) := (locate a).choose_spec.choose_spec
  let key (a : Bad) : Fin (m+1) × K × (Fin m → Fin R) :=
    (index a, pair a, (index a).removeNth a.val)
  have hkey : Function.Injective key := by
    intro a b h
    obtain ⟨hi,hk,hu⟩ : index a = index b ∧ pair a = pair b ∧
        (index a).removeNth a.val = (index b).removeNth b.val :=
      ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2) h⟩
    rw [← hi] at hu
    have wa := witness a
    have wb := witness b
    rw [← hi, ← hk] at wb
    let i := index a
    have reassemble (v : Fin (m+1) → Fin R) :
        i.insertNth (α := fun _ => Fin R) (v i) (i.removeNth v) = v := by simp
    have cx : Cross A enc (i.insertNth (α := fun _ => Fin R) (a.val i) (i.removeNth a.val)) i (decode (pair a)) := by
      rw [reassemble]; exact wa
    have cy : Cross A enc (i.insertNth (α := fun _ => Fin R) (b.val i) (i.removeNth a.val)) i (decode (pair a)) := by
      change i.removeNth a.val = i.removeNth b.val at hu
      rw [hu,reassemble]; exact wb
    have pivot := root_unique hinj i _ _ cx cy
    apply Subtype.ext
    calc
      a.val = i.insertNth (α := fun _ => Fin R) (a.val i) (i.removeNth a.val) := (reassemble _).symm
      _ = i.insertNth (α := fun _ => Fin R) (b.val i) (i.removeNth b.val) := by rw [pivot,hu]
      _ = b.val := reassemble _
  have count := Fintype.card_le_of_injective key hkey
  simpa [Bad, Fintype.card_subtype, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using count

/-- Among all independent uniform draws from R distinct integers on m+1
coordinates, at most 3(m+1)R^m assignments have two different minimizers.
The family may be exponentially large, or empty. -/
theorem signed_isolation (A : Set (Vector (m+1))) (enc : Fin R → ℤ)
    (hinj : Function.Injective enc) [DecidablePred (Tied A enc)] :
    (Finset.univ.filter (Tied A enc)).card ≤ 3 * (m+1) * R^m := by
  simpa using count_crossings (K := Fin 3) id A enc hinj (fun _ h => tied_cross h)

/-- The MVV bound used in Theorem 21 for families identified by their
edge sets. Digits 1 and 2 encode unsigned coefficients 0 and 1. -/
theorem unsigned_isolation (A : Set (Vector (m+1))) (enc : Fin R → ℤ)
    (hinj : Function.Injective enc) (unsigned : ∀ p ∈ A, ∀ i, p i ≠ 0)
    [DecidablePred (Tied A enc)] :
    (Finset.univ.filter (Tied A enc)).card ≤ (m+1) * R^m := by
  have cross (a) (ht : Tied A enc a) : ∃ i, ∃ _k : Unit, Cross A enc a i 2 := by
    obtain ⟨i,k,p,q,hp,hq,ep,eq⟩ := tied_cross ht
    have hk : k = 2 := by
      have h := unsigned p hp.1 i
      by_contra hn
      simp [ep,low,hn] at h
    exact ⟨i,(),p,q,hp,hq,hk ▸ ep,hk ▸ eq⟩
  simpa using count_crossings (K := Unit) (fun _ => 2) A enc hinj cross

abbrev Faults (m f : ℕ) := {F : Finset (Fin m) // F.card ≤ f}

/-- Sorted edge identifiers, padded to length f, inject even when f exceeds m. -/
theorem fault_count (m f : ℕ) : Fintype.card (Faults m f) ≤ (m + 1)^f := by
  let code (F : Faults m f) (i : Fin f) := (F.val.sort (· ≤ ·))[i.val]?
  have mem (F : Faults m f) (v : Fin m) : v ∈ F.val ↔ ∃ i, code F i = some v := by
    rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem?]
    constructor
    · rintro ⟨i,hi⟩
      have hlt := (List.getElem?_eq_some_iff.mp hi).choose_spec
      have hb := (List.getElem?_eq_some_iff.mp hi).choose
      rw [Finset.length_sort] at hb
      exact ⟨⟨i, Nat.lt_of_lt_of_le hb F.property⟩, hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i.val,hi⟩
  have hinj : Function.Injective code := by
    intro F H hh
    apply Subtype.ext
    ext v
    rw [mem F, mem H, hh]
  simpa using Fintype.card_le_of_injective code hinj

abbrev Trial (n m f : ℕ) := Fin n × Fin n × Faults m f

def AnyTie {n m f R : ℕ} (families : Trial n m f → Set (Vector m))
    (enc : Fin R → ℤ) (a : Fin m → Fin R) : Prop :=
  ∃ t, Tied (families t) enc a

/-- Union bound simultaneously over ordered endpoints and all fault sets.
For zero edges there are no distinct incidence vectors. -/
theorem simultaneous_isolation {n m f R : ℕ} (families : Trial n m f → Set (Vector m))
    (enc : Fin R → ℤ) (hinj : Function.Injective enc) [DecidablePred (AnyTie families enc)] :
    (Finset.univ.filter (AnyTie families enc)).card * R ≤
      n^2 * (m+1)^f * (3*m) * R^m := by
  classical
  cases m with
  | zero =>
    have hn (a) : ¬AnyTie families enc a := by
      rintro ⟨_,p,q,_,_,hne⟩
      exact hne (funext fun i => Fin.elim0 i)
    simp [Finset.filter_false_of_mem (fun a _ => hn a)]
  | succ m =>
    let bad (t : Trial n (m+1) f) := Finset.univ.filter (Tied (families t) enc)
    have bound := Finset.card_biUnion_le_card_mul Finset.univ bad (3*(m+1)*R^m)
      (fun t _ => signed_isolation (families t) enc hinj)
    have same : Finset.univ.filter (AnyTie families enc) = Finset.univ.biUnion bad := by
      ext a; simp [AnyTie,bad]
    rw [same]
    have count : Fintype.card (Trial n (m+1) f) ≤ n^2 * ((m+1)+1)^f := by
      simp only [Trial,Fintype.card_prod,Fintype.card_fin]
      rw [pow_two,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fault_count _ _))
    rw [Finset.card_univ] at bound
    calc
      _ ≤ (n^2*((m+1)+1)^f * (3*(m+1)*R^m))*R :=
        Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_right _ count))
      _ = _ := by ring

/-- Clearing denominators, at most n⁻ᶜ of uniform assignments have a tied
minimum in any trial. R ≥ 2 n^(2f+4+c) is compatible with a fixed-bit sampler
on the next power-of-two interval. -/
theorem inverse_polynomial_failure {n m f c R : ℕ}
    (families : Trial n m f → Set (Vector m)) (enc : Fin R → ℤ) (hinj : Function.Injective enc)
    (hn : 2 ≤ n) (hm : 2*m ≤ n*(n-1)) (hR : 2*n^(2*f+4+c) ≤ R)
    [DecidablePred (AnyTie families enc)] :
    (Finset.univ.filter (AnyTie families enc)).card * n^c ≤ R^m := by
  have h₀ : 0 < R := by
    have := Nat.pow_pos (n := 2*f+4+c) (by omega : 0 < n)
    omega
  have hsmall : m+1 ≤ n^2 := by
    have he : n*(n-1)+n=n^2 := by
      rw [← Nat.mul_succ, show (n-1).succ = n by omega, pow_two]
    omega
  have hthree : 3*m ≤ 2*n^2 := by
    have := Nat.le_mul_of_pos_right n (show 0 < n by omega)
    have he : n*(n-1)+n=n^2 := by
      rw [← Nat.mul_succ, show (n-1).succ = n by omega, pow_two]
    omega
  have rate : n^2*(m+1)^f*(3*m)*n^c ≤ R := by
    apply le_trans _ hR
    calc
      _ ≤ n^2 * (n^2)^f * (2*n^2) * n^c := by gcongr
      _ = 2*n^(2*f+4+c) := by rw [← pow_mul, pow_add, pow_add]; ring
  have left := Nat.mul_le_mul_right (n^c) (simultaneous_isolation families enc hinj)
  have right := Nat.mul_le_mul_right (R^m) rate
  apply Nat.le_of_mul_le_mul_right (c := R) _ h₀
  calc
    _ = (Finset.univ.filter (AnyTie families enc)).card * R * n^c := by ring
    _ ≤ _ := left
    _ = n^2*(m+1)^f*(3*m)*n^c*R^m := by ring
    _ ≤ _ := right
    _ = _ := Nat.mul_comm _ _

end RestorableShortestPaths.Isolation
