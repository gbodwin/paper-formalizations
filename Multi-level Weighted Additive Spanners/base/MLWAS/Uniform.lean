import MLWAS.Guard
namespace MLWAS.Guarded
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C S : Finset V} {d t i j : ℕ}
/-- Choice fixes the tie breaking among shortest walks. -/
def step (G : Graph V) (A : Family V) (S : Finset V) (H : Edges V) (x y : V) : Edges V :=
  if h : ∃ d, Walk G G.E x y d then
    guarded G A S H (shortest h).choose_spec.choose x y (shortest h).choose
  else H

theorem step_spec (p : Ready G A H) (hx : x ∈ S) (hy : y ∈ S) :
    Progress G A S H (step G A S H x y) ∧ Covers G (step G A S H x y) (2*G.W) x y := by
  unfold step
  split
  next h =>
    have e := (shortest h).choose_spec.choose_spec
    exact checked p e.1 e.2.2 e.2.1 hx hy
  next h => exact ⟨⟨Subset.rfl,p,le_rfl⟩,fun d r => (h ⟨d,r⟩).elim⟩

def run (G : Graph V) (A : Family V) (S : Finset V) (H : Edges V) : List (V × V) → Edges V
  | [] => H
  | (x,y)::l => run G A S (step G A S H x y) l

theorem run_spec (p : Ready G A H) (l : List (V × V))
    (hs : ∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S) :
    Progress G A S H (run G A S H l) ∧
      ∀ a ∈ l, Covers G (run G A S H l) (2*G.W) a.1 a.2 := by
  induction l generalizing H with
  | nil => exact ⟨⟨Subset.rfl,p,le_rfl⟩,by simp⟩
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨hx,hy⟩ := hs _ (List.mem_cons_self ..)
    change x ∈ S at hx
    change y ∈ S at hy
    obtain ⟨⟨h₁,h₂,h₃⟩,c⟩ := step_spec p hx hy
    obtain ⟨⟨j₁,j₂,j₃⟩,cc⟩ := ih h₂ (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    rw [run]
    refine ⟨⟨h₁.trans j₁,j₂,by omega⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact c.mono j₁
    · exact cc a ha

variable [Fintype V]

theorem lemma_one (p : Phase G t univ A H) (S : Finset V) :
    Spans G (run G A S H (pairs S)) (2*G.W) S ∧
    (run G A S H (pairs S)).card ≤ Fintype.card V * t + Fintype.card V * (t+1) +
      S.card * A.card * (2*G.W+1) ∧ A.card*t ≤ Fintype.card V := by
  obtain ⟨sub,diam,miss⟩ := p.valid
  have ready : Ready G A H := ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  obtain ⟨⟨_,out,cost⟩,cov⟩ := run_spec ready (pairs S) (S := S)
    fun a ha => mem_product.mp (mem_filter.mp (mem_toList.mp ha)).1
  refine ⟨⟨out.sub,?_⟩,?_,by simpa using p.count.1⟩
  · intro a ha b hb
    rcases lt_trichotomy (Fintype.equivFin V a) (Fintype.equivFin V b) with h|h|h
    · exact cov (a,b) (mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩))
    · obtain rfl := (Fintype.equivFin V).injective h
      exact Covers.self
    · exact (cov (b,a) (mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,h⟩))).rev
  · have c := p.count.2
    rw [card_univ] at c
    have l : (reached G A S (run G A S H (pairs S))).card ≤ S.card * A.card * (2*G.W+1) := by
      apply (card_filter_le ..).trans
      simp [slots]
    exact (Nat.le_add_right ..).trans (cost.trans (Nat.add_le_add c l))

def construct (G : Graph V) (S : Finset V) (ht : 0 < t) :=
  run G (initial G ht) S (seed G ht) (pairs S)

theorem construct_spec (G : Graph V) (S : Finset V) (ht : 0 < t) :
    Spans G (construct G S ht) (2*G.W) S ∧
    (construct G S ht).card * t ≤ Fintype.card V * (t*t + (t+1)*t +
      S.card * (2*G.W+1)) := by
  obtain ⟨sp,sz,h⟩ := lemma_one (cluster G univ ht).choose_spec.choose_spec S
  refine ⟨sp,(Nat.mul_le_mul_right t sz).trans ?_⟩
  rw [Nat.mul_add (Fintype.card V) _ (S.card * _), Nat.add_mul _ (S.card * _ * _)]
  apply Nat.add_le_add
  · exact le_of_eq (by ring)
  · convert Nat.mul_le_mul_right (S.card*(2*G.W+1)) h using 1
    ring

def solve (G : Graph V) (S : Finset V) :=
  if h : 0 < printed G S then construct G S h else ∅

theorem uniform (G : Graph V) (S : Finset V) :
    Spans G (solve G S) (2*G.W) S ∧
    ((solve G S).card : ℝ) ≤ 12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W) := by
  unfold solve
  split
  next h =>
    obtain ⟨ok,c⟩ := construct_spec G S h
    refine ⟨ok,?_⟩
    let n := Fintype.card V
    let m := (construct G S h).card
    let t := printed G S
    let r := Real.sqrt ((S.card:ℝ)*G.W)
    have pos : 0 < (S.card:ℝ)*G.W := Real.sqrt_pos.mp (Nat.ceil_pos.mp h)
    have w : (1:ℝ) ≤ G.W := by
      have : 0 < G.W := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at pos
      exact_mod_cast this
    have a : (1:ℝ) ≤ S.card := by
      have : 0 < S.card := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at pos
      exact_mod_cast this
    have hp : 1 ≤ r := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le a w)
    have lo : r ≤ t := Nat.le_ceil r
    have hi : (t:ℝ) ≤ 2*r := (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)
    have bound : (S.card:ℝ)*(2*G.W+1) ≤ 3*(t:ℝ)^2 := by
      calc
        _ ≤ (S.card:ℝ)*(3*G.W) := by gcongr; linarith
        _ = 3*r^2 := by unfold r; rw [Real.sq_sqrt pos.le]; ring
        _ ≤ _ := by gcongr
    have cc : (m:ℝ)*t ≤ n*((t:ℝ)*t+(t+1)*t + S.card*(2*(G.W:ℝ)+1)) := by
      exact_mod_cast c
    change (m:ℝ) ≤ 12*n*r
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (hp.trans lo))
    calc
      _ ≤ (n:ℝ)*(6*t*t) := by
        apply cc.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [hp.trans lo]
      _ = 6*(n:ℝ)*t*t := by ring
      _ ≤ 6*(n:ℝ)*(2*r)*t := by gcongr
      _ = _ := by ring
  next h =>
    refine ⟨⟨empty_subset _,?_⟩,by simp only [card_empty,Nat.cast_zero]; positivity⟩
    intro a ha b _ d p
    cases p with
    | nil => exact ⟨_,.nil _,Nat.zero_le _⟩
    | cons e _ =>
      have hw : 0 < G.W := (G.bounds _ e).1.trans (G.bounds _ e).2
      have hs := card_pos.mpr ⟨_,ha⟩
      apply False.elim ∘ h
      unfold printed
      exact Nat.ceil_pos.mpr (by positivity)

end
end MLWAS.Guarded
