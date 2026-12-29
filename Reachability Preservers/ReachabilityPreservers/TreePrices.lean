import ReachabilityPreservers.Blend
namespace ReachabilityPreservers.MDGC
open Run Finset
variable {V : Type*} {L : List (CutPlan V)} {z : Run.Trace (CutPlan V)}

def massAt (i : Item V) (a : CutPlan V) : ℚ := if (a i.1).1 = i.2 then 1 else 0
def planRates (p : V × V) (a : CutPlan V) := (a p).2
def combinePrices (t : Tree V) (z : Run.Trace (CutPlan V)) : Prices V :=
  let c := z (fun _ => 1)
  ⟨c,fun p => z (massAt (p,false))/c,fun u i => blend z (massAt i) (planRates i.1) t u⟩

theorem massAt_nn (i : Item V) (a : CutPlan V) : 0 ≤ massAt i a := by unfold massAt;split <;> simp

theorem first_prices (h : Lin L z) (t : Tree V) (i : Item V) :
    (combinePrices t z).initial i = z (massAt i) := by
  obtain ⟨p,b⟩ := i
  have e : z (fun _ => 1) = z (massAt (p,false)) + z (massAt (p,true)) := by
    rw [← h.add]
    apply h.ext
    intro a _
    cases f : (a p).1 <;> simp [massAt,f]
  have l := h.nn (f := massAt (p,false)) fun _ _ => massAt_nn _ _
  have r := h.nn (f := massAt (p,true)) fun _ _ => massAt_nn _ _
  have k := ratio_clip _ _ l (show z (massAt (p,false)) ≤ z (fun _ => 1) by linarith)
  cases b
  · exact k
  simp only [Prices.initial,combinePrices,↓reduceIte,mul_sub,mul_one,k]
  linarith

variable [LinearOrder V]
theorem collected (h : Lin L z) (t : Tree V) (Q : Graph V) (x : Rates) :
    let j := combinePrices t z
    z (fun a => cutRow t Q a x) = estimate j Q [] j.initial 1 (fill x [] t) - j.reward := by
  intro j
  simp only [cutRow]
  rw [h.sub,h.sum,estimate,split_pair]
  apply congrArg (· - z (fun _ => 1))
  apply sum_congr rfl
  intro p _
  let T := fill x [] t
  let F := fun i : Item V => fun a : CutPlan V => massAt i a * support (key i) (planRates i.1 a) 1 T
  have e : z (fun a => branch p (a p) T) = z (F (p,false)) + z (F (p,true)) := by
    rw [← h.add]
    apply h.ext
    intro a _
    cases f : (a p).1 <;> simp [F,branch,massAt,planRates,f,key]
  have c (i : Item V) : z (F i) = j.initial i *
      support (key i) (fun u => j.pass (u++[]) i) 1 T := by
    rw [show j.initial i = _ from first_prices h t i]
    simp only [List.append_nil]
    exact blended h _ (planRates i.1) (massAt i) (massAt_nn i) t x 1 []
  exact e.trans (congrArg₂ (· + ·) (c _) (c _))
end ReachabilityPreservers.MDGC
