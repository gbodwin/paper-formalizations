import LocalError.WideTrial
import LocalError.AllCosts
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {vs : List V}

theorem wide_stack_spec (hdv : vs.Nodup) (hvs : vs.toFinset = univ) (P : Finset (V × V))
    (r j : ℕ) (hr : 0 < r) (hl : r^2 ≤ 3 * Fintype.card V) (he : Fintype.card V ≤ r^5)
    (X : Purchases N (r^2) (Fintype.card V/r^4)) :
    let K := X.output
    ∃ E : Finset (Stack V (r^2) j),
      128^j * E.card ≤ P.card * Fintype.card (Stack V (r^2) j) ∧
      (∀ f : Stack V (r^2) j, N.Valid (wide_stackGraph vs K f) ∧
        (wide_stackGraph vs K f).card ≤ j*(blocks*(601*(Fintype.card V*r^2)))) ∧
      ∀ f, f ∉ E → N.Spans P (wide_stackGraph vs K f) 4 := by
  intro K
  let n := Fintype.card V
  have hd : 0 < r^2 := Nat.pow_pos hr
  have hn : 0 < Fintype.card V := by omega
  have ht : n ≤ r^2*(r^2*(n/r^4+1)) := by
    rw [← mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le

  have he' : n ≤ r^3*(r^2*1) := by rw [show r^3*(r^2*1) = r^5 by ring]; exact he
  have hk : r^3*r^3*(n/r^4) ≤ n*r^2 := by
    calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
  have T := wide_trial_spec hdv hvs P (r^2) (r^3) (n/r^4) X hn ht he' hk
  have hs (x : PairTape V (r^2)) : wide_completed vs x = true ↔
      x ∈ (wide_passed V n (6*r^2) ×ˢ wide_passed V (r^2*1) 6) := by
    simp only [wide_completed,Bool.and_eq_true,wide_passes hdv hvs,mem_product,n]
  have amp := T.exhaustion blocks blockBound (wide_completed vs) hs (wide_completedBound _ hd hn)
  obtain ⟨_,_,hb,E,_,hf,hg⟩ := amp.repeatBound j
  have hu : Fintype.piFinset (δ := fun _ : Fin j => Fin blocks → PairTape V (r^2))
      (fun _ => univ) = univ := by ext f; simp
  rw [hu,card_univ] at hf
  rw [hu] at hb hg
  exact ⟨E,hf,fun f => hb f (mem_univ _),fun f h => hg f (mem_univ _) h⟩


theorem real_all (N : Network V) (vs : List V) (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (hn : 0 < Fintype.card V) (j : ℕ) :
    let n := Fintype.card V
    let r := DP.fifth n
    ∃ (K : Finset V → Finset V → Finset (Sym2 V)) (E : Finset (Stack V (r^2) j)),
      128^j * E.card ≤ n^2 * Fintype.card (Stack V (r^2) j) ∧
      (∀ f : Stack V (r^2) j, N.Valid (wide_stackGraph vs K f) ∧
        (wide_stackGraph vs K f).card^5 ≤ (3846400*j)^5*n^7) ∧
      ∀ f, f ∉ E → N.Spans univ (wide_stackGraph vs K f) 4 := by
  intro n r
  obtain ⟨hr,hl,he,hu⟩ := DP.fifth_spec hn
  obtain ⟨H,hH⟩ := N.initLight (r^2)
  choose U hU using N.chooseTrees
  choose J hJ using fun S => N.chooseBridges H (n/r^4) S S
  let X : Purchases N (r^2) (n/r^4) := ⟨H,U,J,hH,hU,hJ⟩
  obtain ⟨E,ex,h,g⟩ := wide_stack_spec hdv hvs univ r j hr hl he X
  rw [card_univ,Fintype.card_prod,← pow_two] at ex
  refine ⟨X.output,E,ex,fun f => ⟨(h f).1,(Nat.pow_le_pow_left (h f).2 5).trans ?_⟩,g⟩
  change r^5 ≤ 2^5*n at hu
  change (j*(1600*(601*(n*r^2))))^5 ≤ _
  calc
    _ = (961600*j*n)^5*(r^5)^2 := by ring
    _ ≤ (961600*j*n)^5*(2^5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = _ := by ring

theorem dp_stack [DecidableRel N.G.Adj] {w : Sym2 V → ℚ}
    (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (hw : ∀ e, (w e : ℝ) = N.w e) (P : Finset (V × V))
    (r j : ℕ) (hr : 0 < r) (hl : r^2 ≤ 3 * Fintype.card V) (he : Fintype.card V ≤ r^5) :
    let K := DP.mapAt N.G vs w r
    ∃ E : Finset (Stack V (r^2) j),
      128^j * E.card ≤ P.card * Fintype.card (Stack V (r^2) j) ∧
      (∀ f : Stack V (r^2) j, N.Valid (wide_stackGraph vs K f) ∧
        (wide_stackGraph vs K f).card ≤ j*(blocks*(601*(Fintype.card V*r^2)))) ∧
      ∀ f, f ∉ E → N.Spans P (wide_stackGraph vs K f) 4 := by

  have hv (v : V) : v ∈ vs := List.mem_toFinset.mp (hvs.symm ▸ mem_univ v)
  let H := Ordered.seed N.G vs w (r^2)
  let X : Purchases N (r^2) (Fintype.card V/r^4) :=
    ⟨H,fun A => (DP.gather vs A (DP.tree N.G vs w)).edges,
      fun B => (DP.gather vs B (DP.links N.G vs w H (Fintype.card V/r^4) B)).edges,
      Ordered.seed_spec hv hw _,DP.trees_spec hv hw,DP.bridges_spec hv hw H _⟩
  exact wide_stack_spec hdv hvs P r j hr hl he X
end LocalError.Raised
