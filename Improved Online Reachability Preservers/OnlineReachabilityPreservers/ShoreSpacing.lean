import OnlineReachabilityPreservers.ShoreBins

/-! First thin the marking to force a skipped bin on every surviving
diagonal. Only then take a class of vertices with a common rank. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Comparison HalfCrossing LastArc
variable {n p W g b q : ℕ} {src rows out : Family n p}

theorem spacing (ss : ∀ i, (rows i).Nodup) (pb : 0 < b)
    (labels : BinLabels src rows W g b) :
    ∃ mid : Family n p, (∀ i, (mid i).Sublist (rows i)) ∧ mass rows ≤ 8*b*mass mid ∧
      ∀ i, ∀ x ∈ mid i, ∀ y ∈ mid i, Tight src mid W i x y → Across src rows W g i x y := by
  obtain ⟨c,proper⟩ := labels
  obtain ⟨tmp,sub,first,apart⟩ := separate_bins ss src W g
  let : NeZero b := ⟨pb.ne'⟩
  obtain ⟨mid,part,second,same⟩ := largest_class tmp (fun i => (sub i).nodup (ss i)) c
  have incl i := (part i).trans (sub i)
  refine ⟨mid,incl,?_,?_⟩
  · rw [Fintype.card_fin] at second
    rw [mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ second)
  intro i x hx y hy edge
  have h := edge.bounds
  have a : lowEnd src W i x / g ≤ highEnd src W i x / g := Nat.div_le_div_right min_le_max
  have d : highEnd src W i x / g ≤ lowEnd src W i y / g := Nat.div_le_div_right h.1
  have ne : lowEnd src W i x / g ≠ lowEnd src W i y / g := by
    intro eq
    exact h.2.ne (proper i x ((incl i).subset hx) y ((incl i).subset hy)
      (a.antisymm (d.trans eq.ge)) eq (same i x hx y hy))
  obtain ⟨off,next⟩ := apart i x ((part i).subset hx) y ((part i).subset hy) ne
  exact ⟨edge.lift ss incl,by omega⟩

def Hub (src rows : Family n p) (W g q : ℕ) (i : Fin p) (x : Fin n) :=
  Run (Across src rows W g i) q x ∧ Run (flip (Across src rows W g i)) q x

theorem hub_colors (pq : 0 < q) (miss : ∀ i, ∀ x ∈ out i, ¬ Hub src rows W g q i x) :
    ∃ c : Fin p → Fin n → Bool × Fin q, ∀ i, ∀ x ∈ out i, ∀ y ∈ out i,
      Across src rows W g i x y → c i x ≠ c i y := by
  classical
  let E := Across src rows W g
  choose a ha using fun i => rank (E i) pq
  choose b hb using fun i => rank (flip (E i)) pq
  let tag (i x) := if Run (E i) q x then (true,b i x) else (false,a i x)
  refine ⟨tag,?_⟩
  intro i x hx y hy step id
  by_cases ax : Run (E i) q x <;> by_cases ay : Run (E i) q y <;> simp [tag,ax,ay] at id
  · exact hb i y x (fun t => miss i y hy ⟨ay,t⟩) (fun t => miss i x hx ⟨ax,t⟩) step id.symm
  exact ha i x y ax ay step id

theorem spaced_class (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i))
    (pb : 0 < b) (pq : 0 < q) (labels : BinLabels src rows W g b)
    (miss : ∀ i, ∀ x ∈ out i, ¬ Hub src rows W g q i x) :
    ∃ kept : Family n p, (∀ i, (kept i).Sublist (out i)) ∧ mass out ≤ 96*b*q*mass kept ∧
      ∀ i, ∀ x ∈ kept i, ∀ y ∈ kept i,
        shade src W (lowEnd src W) i x = shade src W (lowEnd src W) i y ∧
        ¬ Tight src kept W i x y := by
  have nd i := (sub i).nodup (ss i)
  obtain ⟨c,proper⟩ := hub_colors pq miss
  obtain ⟨t,ok⟩ := labels
  have reduced : BinLabels src out W g b := ⟨t,fun i x hx y hy =>
    ok i x ((sub i).subset hx) y ((sub i).subset hy)⟩
  obtain ⟨mid,part,first,edge⟩ := spacing nd pb reduced
  have simple i := (part i).nodup (nd i)
  let : NeZero q := ⟨pq.ne'⟩
  obtain ⟨kept,cut,last,same⟩ := largest_class mid simple
    (fun i x => (shade src W (lowEnd src W) i x,c i x))
  have incl i := (cut i).trans (part i)
  refine ⟨kept,incl,?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at last
    change mass mid ≤ _ * mass kept at last
    exact (first.trans (Nat.mul_le_mul_left _ last)).trans_eq (by ring)
  intro i x hx y hy
  have eq := same i x hx y hy
  refine ⟨congrArg Prod.fst eq,fun e => ?_⟩
  have step := edge i x ((cut i).subset hx) y ((cut i).subset hy) (e.lift simple cut)
  exact proper i x ((incl i).subset hx) y ((incl i).subset hy)
    ⟨step.1.lift ss sub,step.2⟩ (congrArg Prod.snd eq)

end OnlineReachabilityPreservers.Shore
