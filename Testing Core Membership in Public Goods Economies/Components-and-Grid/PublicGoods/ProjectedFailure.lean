import PublicGoods.SecondRound
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.SecondRound

abbrev S : Finset A := {0,1}
abbrev firstAgent : S := ⟨0,by decide⟩
abbrev nextAgent : S := ⟨1,by decide⟩
local instance : Nonempty S := ⟨firstAgent⟩
def cap := restrict S a
def target := restrict S (game.u a)
def pair := game.project S
def better : Vec S := fun i => if i.val = 0 then 1 else 3/5

theorem casesS (i : S) : i = firstAgent ∨ i = nextAgent := by
  obtain ⟨i,hi⟩ := i
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr rfl

theorem pair_value (x : Vec S) (i : S) :
    pair.u x i = if i.val = 0 then
      min ((3 + (x firstAgent + x nextAgent) - 3*x i)/5) ((x firstAgent + x nextAgent)/5)
      else (3 + (x firstAgent + x nextAgent) - 3*x i)/5 := by
  change u (pad S x) i = _
  have hp : pad S x 2 = 0 := pad_sup S x 2 (by decide)
  have hz : pad S x 0 = x firstAgent := pad_val S x firstAgent
  have ho : pad S x 1 = x nextAgent := pad_val S x nextAgent
  simp only [u,linear,extra,mass3,pad_val,hp,hz,ho,mul_zero,add_zero]

theorem both (i : S) : target i = 3/5 ∧ cap i = 1/2 := ⟨pay i,rfl⟩
theorem gains :
    pair.u cap firstAgent - target firstAgent = -2/5 ∧
    pair.u cap nextAgent - target nextAgent = -1/10 := by
  simp only [pair_value,(both _).1,(both _).2]
  norm_num [firstAgent,nextAgent]

theorem upper (x : Vec S) : pair.gain target x ≤ (x firstAgent + x nextAgent)/5 - 3/5 := by
  apply (pair.gain_le target x firstAgent).trans
  rw [pair_value,(both _).1]
  simp only [firstAgent,↓reduceIte]
  exact sub_le_sub (min_le_right _ _) le_rfl

theorem optimum : pair.Opt cap target cap ∧ pair.gain target cap = -2/5 ∧
    ∀ y, pair.Opt cap target y → y = cap := by
  have hb : cap ∈ Icc 0 cap := ⟨fun i => by change (0:ℝ) ≤ 1/2;norm_num,le_refl cap⟩
  have hl : -2/5 ≤ pair.gain target cap := by
    apply (Finset.le_inf'_iff _ _).mpr
    intro i _
    rcases casesS i with rfl|rfl
    · exact gains.1.ge
    linarith [gains.2]
  have he : pair.gain target cap = -2/5 :=
    le_antisymm ((pair.gain_le _ _ firstAgent).trans gains.1.le) hl
  have bounds (y : Vec S) (hy : y ∈ Icc 0 cap) (i : S) : y i ≤ 1/2 :=
    (hy.2 i).trans (both i).2.le
  refine ⟨⟨hb,?_⟩,he,?_⟩
  · intro y hy
    change pair.gain target y ≤ pair.gain target cap
    linarith [upper y,bounds y hy firstAgent,bounds y hy nextAgent]
  intro y hy
  have hg : pair.gain target cap ≤ pair.gain target y := hy.2 hb
  ext i
  rw [(both i).2]
  rcases casesS i with rfl|rfl <;>
    linarith [upper y,bounds y hy.1 firstAgent,bounds y hy.1 nextAgent]

theorem strict_improvement : better ∈ Box ∧ ∀ i, pair.u cap i < pair.u better i := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rcases casesS i with rfl|rfl <;> norm_num [better,firstAgent,nextAgent]
  · intro i
    rcases casesS i with rfl|rfl <;> norm_num [better,firstAgent,nextAgent]
  intro i
  rw [pair_value,pair_value]
  rcases casesS i with rfl|rfl <;>
    norm_num [better,cap,restrict,a,firstAgent,nextAgent]

theorem lemma18_failure :
    pair.Opt (restrict S a) (restrict S (game.u a)) cap ∧
    (∀ y, pair.Opt cap target y → y = cap) ∧
    pair.u cap ≤ target ∧ ¬ pair.WeakPareto cap ∧ ¬ pair.Pareto cap ∧
    pair.u cap firstAgent - target firstAgent < pair.u cap nextAgent - target nextAgent := by
  have hn : ¬ pair.WeakPareto cap :=
    fun h => h better strict_improvement.1 strict_improvement.2
  exact ⟨optimum.1,optimum.2.2,game.project_bound S inside.box,hn,fun h => hn h.weak,
    by linarith [gains.1,gains.2]⟩
end PublicGoods.SecondRound
