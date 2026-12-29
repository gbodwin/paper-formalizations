import Ram.Rows
namespace Directed.Ram
open Finset Difference
variable {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {u : V → ℚ}

def dist (K : ℕ) (u : V → ℚ) (a b : V) : Paid ℚ :=
  let w := write (ids V) fun i => (Serial.ticks K (u i),6)
  let t := rounds G K w.1 b (Fintype.card V)
  let d := get K a t.1
  ((d.1:ℚ)/K,w.2+t.2+d.2+7)

def distFee (n : ℕ) := (1+n*13)+(n+1)*layerFee n+(1+5*n)+7
def scores (K : ℕ) (u : V → ℚ) (a : V) := write (ids V) (dist G K u a)
def scoreFee (n : ℕ) := 1+n*(distFee n+7)
def fetch (t : Store V ℚ) (i : V) := (get 0 i t).1

theorem dist_spec (hk : 0 < K) (nn : ∀ i, 0 ≤ u i) (gr : ∀ i, Whole K (u i)) (a b : V) :
    (dist G K u a b).1 = Program.metric G u a b ∧ (dist G K u a b).2 ≤ distFee (Fintype.card V) := by
  let w := fun i => Serial.ticks K (u i)
  obtain ⟨x,y⟩ := rounds_spec G K w b (Fintype.card V)
  have c := write_fee (l:=ids V) (f:=fun i => (w i,6)) (p:=6) (fun _ _ => le_rfl)
  rw [ids_size] at c
  have z := get_fee K a (row (labels G K w b (Fintype.card V)))
  rw [row,table,List.length_map,ids_size] at z
  dsimp only [dist]
  rw [show (write (ids V) (fun i => (Serial.ticks K (u i),6))).1 = row w from write_eq ..]
  change ((get K a (rounds G K (row w) b _).1).1:ℚ)/K = _ ∧ _
  rw [x]
  constructor
  · rw [row,get_eq _ _ (ids_all a),label_exact nn (fun i => Serial.exact_ticks (gr i) (nn i))]
    exact mul_div_cancel_right₀ _ (by positivity)
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c y) z) _

theorem scores_spec (hk : 0 < K) (nn : ∀ i, 0 ≤ u i) (gr : ∀ i, Whole K (u i)) (a : V) :
    let r := scores G K u a
    fetch r.1 = Program.metric G u a ∧ r.2 ≤ scoreFee (Fintype.card V) ∧
      ∀ i, (get 0 i r.1).2 ≤ 1+5*Fintype.card V := by
  have e : (scores G K u a).1 = table (ids V) (Program.metric G u a) := by
    simp only [scores,write_eq,(dist_spec G hk nn gr a _).1]
  have h := write_fee (l:=ids V) (f:=dist G K u a) (fun i _ => (dist_spec G hk nn gr a i).2)
  rw [ids_size] at h
  refine ⟨?_,h,?_⟩
  · funext i
    unfold fetch
    rw [e,get_eq _ _ (ids_all i)]
  intro i
  have q := get_fee 0 i (scores G K u a).1
  simpa only [e,table,List.length_map,ids_size] using q

def pairs (V : Type) [LinearOrder V] [Fintype V] := (ids V) ×ˢ (ids V)
def beginPairs (K : ℕ) :=
  skim (fun j : V × V => let t := dist G K (fun _ => 1/K) j.1 j.2
                         (decide (1 ≤ t.1),t.2+2)) (pairs V)
def initFee (n : ℕ) := 1+n*n*(distFee n+2+6)

theorem init_spec (hk : 0 < K) :
    (beginPairs G K).1.toFinset = Maker.initial G K ∧
    (beginPairs G K).2 ≤ initFee (Fintype.card V) := by
  have d := dist_spec G hk (u:=fun _ => 1/K) (fun _ => by positivity)
    (fun _ => (Difference.init G hk).grid)
  constructor
  · ext j
    rcases j with ⟨a,b⟩
    simp only [beginPairs,skim_eq,pairs,Maker.initial,(d _ _).1,List.mem_toFinset,List.mem_filter,List.mem_product,ids_all,decide_eq_true_eq,mem_filter,mem_univ,true_and]
  · unfold beginPairs
    apply le_trans (skim_fee (p:=distFee (Fintype.card V)+2)
      (fun j _ => Nat.add_le_add_right (d j.1 j.2).2 2))
    simp only [initFee,pairs,List.length_product,ids_size,le_refl]
end Directed.Ram
