import Minimum
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

def dedup {α : Type} [DecidableEq α] : List α → List α × ℕ :=
  List.rec ([],0) fun a _ t =>
    (if a ∈ t.1 then t.1 else a::t.1, t.2 + 4*(t.1.length+1))

theorem dedup_spec {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).1 = l.dedup ∧ (dedup l).2 ≤ 4*l.length^2 := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    change (if a ∈ (dedup l).1 then (dedup l).1 else a::(dedup l).1) = _ ∧
      (dedup l).2 + 4*((dedup l).1.length+1) ≤ _
    rw [ih.1,List.dedup_cons',List.length_cons]
    have := (List.dedup_sublist l).length_le
    exact ⟨rfl,by nlinarith [ih.2]⟩

def allKeys (N : ℕ) :=
  dedup (((List.finRange N).product (List.finRange N)).map (fun z => s(z.1,z.2)))

theorem all_spec (N : ℕ) :
    (allKeys N).1 = catalog N ∧ (allKeys N).2 ≤ 4*(N*N)^2 ∧
    (catalog N).length ≤ N*N := by
  unfold allKeys catalog
  have hh : ((List.finRange N).product (List.finRange N)).length = N*N := by
    exact (List.length_product (List.finRange N) (List.finRange N)).trans (by simp)
  refine ⟨(dedup_spec _).1,?_,?_⟩
  · apply le_trans (dedup_spec _).2
    simp [hh]
  · apply le_trans (List.dedup_sublist _).length_le
    simp [hh]

def emit (p : Ports n m N) (d : Rows n m) (A : Ids m) (v : Key N × ℕ)
    (acc : List (Row N)) :=
  let x := rowPrice p d A v.1
  ((⟨v.2,(ends v.1).1,(ends v.1).2,x.1⟩ : Row N)::acc,x.2+4)

def build (p : Ports n m N) (d : Rows n m) (A : Ids m) :=
  let c := allKeys N
  let entries := c.1.filter (fun k => decide ((p.up A).Adj (ends k).1 (ends k).2))
  let out := sweep (emit p d A) [] entries.zipIdx
  (out.1,8*(N*N+1)+c.2+c.1.length*(12*m+8)+out.2)

theorem build_spec (p : Ports n m N) (d : Rows n m) (A : Ids m) {z : ℕ}
    (hm : m+1 ≤ z) (hN : N*N+1 ≤ z) :
    (build p d A).1 = p.records d A ∧ (build p d A).2 ≤ 64*z^3 := by
  obtain ⟨he,hc,hl⟩ := all_spec N
  unfold build
  dsimp only
  rw [he]
  let xs := (keysOf (p.up A)).zipIdx
  have hx : xs.length ≤ N*N := by
    unfold xs keysOf
    rw [List.length_zipIdx]
    exact (List.length_filter_le _ _).trans hl
  have ho := sweep_spec (emit p d A) [] (24*m+16)
    (by intro v acc;exact Nat.add_le_add_right (row_spec p d A v.1).2 4) xs
  constructor
  · change (sweep (emit p d A) [] xs).1 = xs.map (row (p.price d A))
    rw [ho.1]
    suffices ∀ l : List (Key N × ℕ),
        l.foldr (fun v acc => (emit p d A v acc).1) [] = l.map (row (p.price d A)) from this xs
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.foldr_cons,ih,List.map_cons]
      simp only [emit,row,(row_spec p d A _).1]
  · have hz : 1 ≤ z := by omega
    have h₀ := power hN hz 2 (by decide)
    have h₁ : (catalog N).length*(12*m+8) ≤ z*(12*z) := by gcongr <;> omega
    have h₂ : xs.length*(24*m+16) ≤ z*(24*z) := by gcongr <;> omega
    have h₃ : (N*N)^2 ≤ z^2 := by gcongr;omega
    rw [show z*(12*z) = 12*z^2 by ring] at h₁
    rw [show z*(24*z) = 24*z^2 by ring] at h₂
    have h₄ : z^2 ≤ z^3 := Nat.pow_le_pow_right hz (by decide)
    apply le_trans (Nat.add_le_add_left ho.2 _)
    omega

end LightEFTSpanners.NativeWeighted.Layers.Tariff
