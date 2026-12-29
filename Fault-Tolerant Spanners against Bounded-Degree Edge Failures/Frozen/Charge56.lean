prelude
import Power56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

variable {I : Type} [DecidableEq I] {g : I → Fin N × Fin N} {js : List I}
  {M C H : Nat}

theorem charged (nd : js.Nodup) (wide : 2*M≤H)
    {E : Graph N} {w : LocalGraph.E N → Nat} (cv : Covers (Coordinate.Adj G) E)
    (wc : Cut (Coordinate.Adj G) H w)
    (far : ∀ i ∈ js, ¬Near (Coordinate.Adj G) w H (g i))
    {a : Plan I (LocalGraph.E N)} (pack : Routes g id js G 1 M C a) :
    js.length * H ≤ mass E w * (4*C) := by
  have supp (j) (hj : j ∈ a) (e) (he : e ∈ j.2) : ValidArc (Coordinate.Adj G) e :=
    .inr (.inl ((pack.1 j hj).2.2 e he))
  have m : js.length * H ≤ mass (used a) w * 2 := by
    let f := fun (i : I) (j : I × Graph N) => hit i j.1 * H
    have start : js.length * H ≤ mass js (fun i => mass a (f i)) := by
      rw [←mconst]
      apply mono; intro i hi
      unfold f;rw [mscale]
      exact Nat.le_mul_of_pos_left H (pack.2.1 _ hi)
    rw [swapMass] at start
    apply Nat.le_trans start
    rw [used,mjoin,←mscale]
    apply mono
    intro j hj
    apply one_owner nd (j:=j.1)
    · intro i hi
      by_cases eq : i=j.1
      · subst i
        have a := Moving.separation (w:=w) (a:=g j.1) wide (pack.1 j hj).1
          (supp j hj) (pack.1 j hj).2.1
        simpa [sep,far j.1 hi,f,hit] using a
      · simp [f,hit,Ne.symm eq]
    · intro i _ ne; simp [f,hit,ne]
  apply Nat.le_trans m
  apply cut_charge wc cv
  · intro e he
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
    exact supp j hj e he
  · intro e
    unfold Moving.physical
    rw [mplus]
    have := pack.2.2 e
    have := pack.2.2 e.swap
    omega

omit [DecidableEq I] in
theorem bins (hw : 0<b) (big : W ≤ q*b) (pos : 0<s*h)
    (test : ∀ (X : Graph N), Local (Coordinate.Adj G) h X → Directed id X b →
      ∃ a, Routes X.get id (LocalGraph.vs X.length) G 1 M C a)
    (wide : 2*M≤s*h) (hi : q*(4*C)≤B) :
    Expands G W h s B := by
  classical
  intro D units localD E cv w wc
  let R := fun e => ¬Near (Coordinate.Adj G) w (s*h) e
  let S := D.filter fun e => decide (R e)
  have eq : mass D (sep (Coordinate.Adj G) w (s*h)) = S.length := by
    unfold S
    clear units localD
    induction D with
    | nil => rfl
    | cons a l ih =>
      rw [mcons,List.filter_cons,ih]
      by_cases h : R a
      · simp [h,sep,show ¬Near _ _ _ _ from h,Nat.add_comm]
      · simp [h,sep,show Near _ _ _ _ from Classical.byContradiction h]
  have l : Directed id S (q*b) := by
    intro d v
    exact Nat.le_trans (filter_mass D _ _) (Nat.le_trans (units d v) big)
  have z : S.length≤q*(mass E w*(4*C)/(s*h)) := by
    apply spread hw l
    intro X sub cap
    have xl : Local (Coordinate.Adj G) h X :=
      fun a ha => localD a (List.mem_filter.mp (sub ha)).1
    obtain ⟨a,p⟩ := test X xl cap
    have f : ∀ i ∈ LocalGraph.vs X.length, ¬Near (Coordinate.Adj G) w (s*h) (X.get i) :=
      fun i _ => of_decide_eq_true (List.mem_filter.mp (sub (X.get_mem i))).2
    have c := charged (LocalGraph.nd _) wide cv wc f p
    rw [LocalGraph.size] at c
    exact (Nat.le_div_iff_mul_le pos).mpr c
  rw [eq,Nat.mul_one]
  apply Nat.le_trans (Nat.mul_le_mul_right _ z)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hi
end Pure56
