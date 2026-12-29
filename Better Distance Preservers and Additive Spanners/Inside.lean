import ProductLaw
namespace Better.Noise
open Finset MeasureTheory
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

theorem favor (H : SimpleGraph V) :
    ∃ (δ : ℝ) (U : Sym2 V → ℝ), Good δ U ∧ δ*Fintype.card V < 1/2 ∧
      (∀ e ∈ H.edgeSet, U e < δ) ∧ (∀ e ∉ H.edgeSet, 1/2 < U e) := by
  classical
  let δ := 1 / (2*((Fintype.card V:ℝ)+1))
  have pos : 0 < δ := by unfold δ;positivity
  have small : δ < 1 := by
    unfold δ
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
  have tiny : δ*(Fintype.card V:ℝ) < 1/2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let box := fun e => if e ∈ H.edgeSet then Set.Ioo 0 δ else Set.Ioo (1/2:ℝ) 1
  let S := Set.univ.pi box
  have op : IsOpen S := isOpen_set_pi (Set.finite_univ) (fun e _ => by
    unfold box;split <;> exact isOpen_Ioo)
  have ne : S.Nonempty := by
    refine ⟨fun e => if e ∈ H.edgeSet then δ/2 else 3/4,?_⟩
    intro i _
    by_cases e : i ∈ H.edgeSet
    · simp only [box,e,ite_true,Set.mem_Ioo];constructor <;> linarith
    norm_num [box,e]
  have ex : ∃ U ∈ S, Separates U := by
    by_contra! bad
    exact (op.measure_pos volume ne).ne'
      (measure_mono_null (fun u hu => bad u hu) (ae_iff.mp generic))
  obtain ⟨U,hU,gen⟩ := ex
  have low (e) (he : e ∈ H.edgeSet) : 0 < U e ∧ U e < δ := by
    simpa [box,he] using hU e (Set.mem_univ _)
  have high (e) (he : e ∉ H.edgeSet) : 1/2 < U e ∧ U e < 1 := by
    simpa [box,he] using hU e (Set.mem_univ _)
  refine ⟨δ,U,⟨pos,by linarith,?_,gen⟩,tiny,fun e he => (low e he).2,fun e he => (high e he).1⟩
  intro e
  by_cases h : e ∈ H.edgeSet
  · exact ⟨(low e h).1,(low e h).2.trans small⟩
  exact ⟨lt_trans (by norm_num) (high e h).1,(high e h).2⟩

/-- Every preserver contains a globally consistent suboverlay. -/
theorem consistent_inside (le : H ≤ G) (conn : ∀ x y, G.Reachable x y)
    (P : Arcs V) (keep : ∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) :
    ∃ π : Scheme G, Consistent π ∧ overlay π P ⊆ H.edgeSet := by
  obtain ⟨δ,U,h,tiny,low,high⟩ := favor H
  obtain ⟨π,consistent,opt,_⟩ := consistent_scheme G conn h
  refine ⟨π,consistent,?_⟩
  rintro _ ⟨p,hp,i,hi,rfl⟩
  obtain ⟨v⟩ := (paths_iff le P).mp keep p hp (conn _ _)
  have inc : arcs H ⊆ arcs G := by
    rintro ⟨x,y⟩ e
    exact mem_arcs.mpr (le (mem_arcs.mp e))
  let w := v.w.mono inc
  have nle : (π p).n = v.n := le_antisymm ((π p).sh w) (v.sh (π p).w)
  have cost := opt p w
  rw [expand,expand,congrArg (fun k : ℕ => (k:ℝ)) nle,add_le_add_iff_left,mul_le_mul_iff_right₀ h.pos] at cost
  have bound : energy U w ≤ (v.n:ℝ)*δ := by
    calc
      _ ≤ ∑ _ ∈ range v.n, δ := sum_le_sum fun j hj =>
        (low _ (H.mem_edgeSet.mpr (mem_arcs.mp (v.w.step j (mem_range.mp hj))))).le
      _ = _ := by simp
  have card : (v.n:ℝ) ≤ Fintype.card V := by
    have inj : Function.Injective (fun j : Fin v.n => v.w.atV j.val) := fun j k e =>
      Fin.ext (v.w.inj inc v.sh j.isLt.le k.isLt.le e)
    have sz := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at sz
    exact_mod_cast sz
  have sm : energy U (π p).w < 1/2 :=
    (cost.trans bound).trans_lt ((mul_le_mul_of_nonneg_right card h.pos.le).trans_lt
      (by rw [mul_comm];exact tiny))
  by_contra out
  have ge : U s((π p).w.atV i,(π p).w.atV (i+1)) ≤ energy U (π p).w :=
    single_le_sum (f := fun j => U s((π p).w.atV j,(π p).w.atV (j+1)))
      (fun _ _ => (h.box _).1.le) (mem_range.mpr hi)
  exact (high _ out).not_ge (ge.trans sm.le)
end Better.Noise
