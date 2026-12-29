import TokenProof.Flow
import Final.Peel
open Finset
open scoped Classical
namespace TokenProof
noncomputable section

lemma band_of_split {h d c n m : ℕ} (hh : 0 < h) (hd : 0 < d)
    (big : h*(h*d) ≤ c) (size : n = c/(h*d))
    (lower : c < (m+1)*n) (upper : m*n < c+n) : Band (h*d) h m := by
  have ha : 0 < h*d := by positivity
  have lo : n*(h*d) ≤ c := by rw [size]; exact Nat.div_mul_le_self .. 
  have hi : c < n*(h*d)+h*d := by rw [size]; exact Nat.lt_div_mul_add ha
  have hn : h ≤ n := by rw [size]; exact (Nat.le_div_iff_mul_le ha).mpr big
  constructor
  · by_contra! bad
    have t := Nat.mul_le_mul_right n bad
    rw [mul_comm n] at lo
    exact lower.not_ge (t.trans lo)
  · have le : m ≤ h*d+d := by
      by_contra! bad
      have t := Nat.mul_le_mul_right n bad
      have := Nat.mul_le_mul_right d hn
      nlinarith
    nlinarith

variable {X Y : Type} [Fintype X]

theorem clones (f : X → Y) {h d : ℕ} (hh : 0 < h) (hd : 0 < d)
    (big : ∀ x, h*(h*d) ≤ (fib f (f x)).card) :
    ∃ (S : Type) (_ : Fintype S) (slot : X → S) (parent : S → Y),
      (∀ x, parent (slot x) = f x) ∧ regular (h*d) h slot := by
  let U := univ.image f
  let u (x : X) : U := ⟨f x,mem_image_of_mem _ (mem_univ x)⟩
  have size (v : U) : h*(h*d) ≤ (fib u v).card := by
    obtain ⟨x,_,e⟩ := mem_image.mp v.property
    exact (big x).trans (card_le_card fun z hz =>
      mem.mpr (Subtype.ext ((mem.mp hz).trans e)))
  let n (v : U) := (fib u v).card/(h*d)
  let S := Σ v : U, Fin (n v)
  let g (z : S) := z.1
  have cnt (v : U) : (fib g v).card = n v := by
    symm
    apply Eq.trans (show n v = (univ : Finset (Fin (n v))).card by simp)
    apply card_bij (fun i _ => (⟨v,i⟩ : S))
    · intro i _; exact mem.mpr rfl
    · intro i _ j _ e; exact eq_of_heq (Sigma.mk.inj e).2
    · rintro ⟨w,j⟩ hj
      have e : w = v := mem.mp hj
      subst w; exact ⟨j,mem_univ _,rfl⟩
  have pos (v : U) : 0 < (fib g v).card := by
    rw [cnt]
    exact hh.trans_le ((Nat.le_div_iff_mul_le (by positivity : 0 < h*d)).mpr (size v))
  obtain ⟨slot,eq,even⟩ := split u g pos
  refine ⟨S,inferInstance,slot,(fun p => (g p).val),fun x => congrArg Subtype.val (congrFun eq x),?_⟩
  intro v
  exact band_of_split hh hd (size (g v)) (cnt (g v)) (even v).2 (even v).1

theorem degree_sum [Fintype Y] {a h : ℕ} {f : X → Y} (hh : 0 < h)
    (reg : regular a h f) :
    Fintype.card Y*a ≤ Fintype.card X ∧ Fintype.card X ≤ 2*(Fintype.card Y*a) := by
  have bound (y) : (fib f y).card ≤ 2*a := by
    apply Nat.le_of_mul_le_mul_left _ hh
    exact (reg y).2.trans (by nlinarith)
  have total : ∑ y, (fib f y).card = Fintype.card X := by
    simpa [fib] using sum_card_fiberwise_eq_card_filter univ univ f
  have low := sum_le_sum (s := univ) fun y _ => (reg y).1
  have high := sum_le_sum (s := univ) fun y _ => bound y
  rw [total,sum_const,smul_eq_mul,card_univ] at low high
  exact ⟨low,high.trans_eq (by ring)⟩

lemma face_iff {Q : Type} (f : Q → Y → Prop) (P : Finset Q) (q : Q) (y : Y) :
    q ∈ Final.face f P y ↔ q ∈ P ∧ f q y := mem_filter
variable {Q : Type} [Fintype Q] [Fintype Y]
theorem prune (endpt : Q × Bool → Y) (a : ℕ) :
    ∃ P : Finset Q, Fintype.card Q ≤ P.card + Fintype.card Y*a ∧
      ∀ x : P × Bool, a ≤ (fib (fun z : P × Bool => endpt (z.1.val,z.2))
        (endpt (x.1.val,x.2))).card := by
 
  let f (q : Q) (v : Y) := ∃ b, endpt (q,b) = v
  obtain ⟨P,_,hl,c⟩ := Final.peel f univ univ a
  rw [card_univ,card_univ] at hl
  refine ⟨P,hl,fun x => ?_⟩
  let y := endpt (x.1.val,x.2)
  have h : a ≤ (Final.face f P y).card := by
    rcases c y (mem_univ _) with empty|ok
    · have m : x.1.val ∈ Final.face f P y := (face_iff ..).mpr ⟨x.1.property,x.2,rfl⟩
      rw [empty] at m; contradiction
    exact ok
  apply h.trans
  have sub : Final.face f P y ⊆ (fib (fun z : P × Bool => endpt (z.1.val,z.2)) y).image
      (fun z => z.1.val) := by
    intro q hq
    obtain ⟨hp,b,e⟩ := (face_iff ..).mp hq
    exact mem_image.mpr ⟨(⟨q,hp⟩,b),mem.mpr e,rfl⟩
  exact (card_le_card sub).trans card_image_le
end
end TokenProof
