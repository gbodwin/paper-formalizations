import LightEFTSpanners.CorrectedPaidSplit

/-! Compute one representative per vertex, storing the result of
each paid search. Charge the sum of those searches. In the other
branch charge the first safe splice, using its actual query count. -/
namespace LightEFTSpanners.Pack.Meter
open Finset
variable {n k m : ℕ} {E : Type*} [DecidableEq E] {D B : Finset E} {es : List E}

def rootFee (n m k : ℕ) :=
  tablePass n m k + n*scanSlots n (querySlots n m 1)

def reductionFee (n m k : ℕ) :=
  tablePass n m k + paintSlots n m k + (rootFee n m k + splitFee n m k)

def representative (G : Net (Fin n) E) (B : Finset E) (v : Fin n) :=
  let z := seek (ask G B 1 v) (List.finRange n)
  (z.1.getD v,z.2)

def merge (G : Net (Fin n) E) (B : Finset E) (m k : ℕ) :=
  let t := freeze (List.finRange n) (representative G B)
  (remap G (fun v => (read t v).1),tablePass n m k + ∑ v, (read t v).2)

def next (G : Net (Fin n) E) (D : Finset E) (es : List E) (k : ℕ) :
    Reduction n E k × ℕ :=
  let z := color G D es k
  let B := block D z.1
  let fee := tablePass n es.length k + z.2
  if B.Nonempty then
    let r := merge G B es.length k
    (⟨r.1,D \ B,combine (inside z.1 B)⟩,fee+r.2)
  else
    let r := firstSplit G D es k
    (r.1,fee+r.2)

omit [DecidableEq E] in
theorem representative_spec (G : Net (Fin n) E) (hm : B.card ≤ m) (v : Fin n) :
    (representative G B v).1 = root G B v ∧
      (representative G B v).2 ≤ scanSlots n (querySlots n m 1) := by
  obtain ⟨he,hb⟩ := seek_spec (p:=ask G B 1 v) (f:=joined G B 1 v)
    (c:=querySlots n m 1) (List.finRange n) (fun w _ =>
      ⟨(ask_spec _ _ _ _ _).1,ask_bound G hm 1 v w⟩)
  rw [List.length_finRange] at hb
  exact ⟨by simp only [representative,root,he],hb⟩

omit [DecidableEq E] in
theorem merge_spec (G : Net (Fin n) E) (hm : B.card ≤ m) (k : ℕ) :
    (merge G B m k).1 = contract G B ∧ (merge G B m k).2 ≤ rootFee n m k := by
  simp only [merge,read_freeze]
  have he : (fun v => (representative G B v).1) = root G B :=
    funext fun v => (representative_spec G hm v).1
  have hh : ∑ v, (representative G B v).2 ≤
      ∑ _v : Fin n, scanSlots n (querySlots n m 1) :=
    sum_le_sum fun v _ => (representative_spec G hm v).2
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact ⟨by rw [he,contract],Nat.add_le_add_left hh _⟩

theorem next_spec (G : Net (Fin n) E) (hes : ∀ e ∈ D, e ∈ es) (k : ℕ) :
    (next G D es k).1 = reduce G D es k ∧
      (next G D es k).2 ≤ reductionFee n es.length k := by
  obtain ⟨he,hb⟩ := color_spec G hes k
  have hm := size_of_cover hes
  let B := block D (paint D es (canSpan G) k)
  have hB : B.card ≤ es.length := (card_filter_le _ _).trans hm
  unfold next reduce reductionFee
  dsimp only
  rw [he]
  split
  · obtain ⟨ha,hc⟩ := merge_spec G hB k
    exact ⟨by dsimp only [B] at ha; dsimp only; rw [ha],
      Nat.add_le_add (Nat.add_le_add_left hb _) (hc.trans (Nat.le_add_right _ _))⟩
  · obtain ⟨ha,hc⟩ := firstSplit_spec G hm k
    exact ⟨ha,Nat.add_le_add (Nat.add_le_add_left hb _) (hc.trans (Nat.le_add_left _ _))⟩

end LightEFTSpanners.Pack.Meter
