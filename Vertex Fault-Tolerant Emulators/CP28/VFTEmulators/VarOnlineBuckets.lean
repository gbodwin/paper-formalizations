import VFTEmulators.VarTrueCode
namespace VFTEmulators.Inter
open Finset Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k)
local notation "S" => var_span X f b hd t
local notation "H" => Prod.fst (var_state X f b hd t (Input.order X))

theorem var_partialHistory (l : List (Sym2 V)) (z : State V) :
    (l.foldl (var_turn X f b hd t) z).1.Sublist (z.1 ++ l) := by
  induction l generalizing z with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    unfold var_turn step
    dsimp only
    split
    · simp
    exact (List.sublist_cons_self ..).append_left _

theorem var_nodup : (H).Nodup := by
  have m := var_partialHistory X f b hd t X.order ([],∅)
  exact (ordered X.G X.W).2.1.sublist m

def var_post (a : Sym2 V) := (var_pre X f b hd t a).1 ++ [a]

theorem var_post_prefix {a : Sym2 V} (m : a ∈ S) : var_post X f b hd t a <+: H := by
  obtain ⟨r,eq,_⟩ := X.splitAt (Length.var_input X f b hd t m)
  have yes := (var_viewAt X f b hd t (Length.var_input X f b hd t m)).2.mp m
  have h : H = (r.foldl (var_turn X f b hd t) (var_turn X f b hd t (var_pre X f b hd t a) a)).1 := by
    rw [eq];simp [var_state,var_turn,List.foldl_append,var_pre]
  have inc (l : List (Sym2 V)) (z : State V) : z.1 <+: (l.foldl (var_turn X f b hd t) z).1 := by
    induction l generalizing z with
    | nil => exact List.prefix_refl _
    | cons e l ih =>
      apply List.IsPrefix.trans _ (ih (var_turn X f b hd t z e))
      unfold var_turn step
      dsimp only
      split <;> simp
  rw [h]
  apply List.IsPrefix.trans _ (inc r _)
  unfold var_turn step var_post
  dsimp only
  unfold var_Can at yes
  rw [dite_eq_left yes]

def var_buckets : View (BucketV b H) S k :=
  let J := partitioned b H
  let π := owner b H
  let lift := projectEdge π
  have inc : ∀ e ∈ J, lift e ∈ S := fun e h =>
    List.mem_toFinset.mpr (partitioned_mem b H e h)
  ⟨J,π,fun e => X.rank (lift e),fun e => var_faults X f b hd t (lift e),
    fun _ a _ c eq => partitioned_unique b H a c
      (Length.var_inj X f b hd t (inc _ a) (inc _ c) eq),inc,partitioned_unique b H⟩

structure var_Realizes (D : View B S k) : Prop where
  rank : ∀ e, D.rank e = X.rank (projectEdge D.π e)
  fault : ∀ e, D.F e = var_faults X f b hd t (projectEdge D.π e)
  loc : Local D b H
  size : D.G.card = (S).card

theorem var_realized : var_Realizes X f b hd t (var_buckets X f b hd t) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,partitioned_size b H⟩
  intro a m e n x ha he
  exact (cell_bucket (b := b) (h := H) m ha).trans (cell_bucket n he).symm

variable {X f b hd t}
variable {D : View B (var_span X f b hd t) k}
omit [DecidableEq B] in

theorem var_liftRecord (real : var_Realizes X f b hd t D) :
    GreedyRecord D.G D.π D.rank D.F f k X.G X.W
      (fun e => (var_pre X f b hd t (projectEdge D.π e)).2) := by
  obtain ⟨ranks,faultEq,_,_⟩ := real
  let z := var_actualRecord X f b hd t
  have adj (e) (he : e ∈ D.G) : Adj X.G (leftEnd D.π e) (rightEnd D.π e) := by
    have m := Length.var_input X f b hd t (D.inc _ he)
    exact ⟨X.simple _ _ m,m⟩
  refine ⟨?_,adj,?_⟩
  · intro e he
    rw [faultEq]
    have h := z.witness _ (D.inc _ he)
    simp only [leftEnd,rightEnd,id_eq] at h
    rcases Sym2.eq_iff.mp (orient_eq (projectEdge D.π e)) with a|a
    · rw [a.1,a.2] at h;exact h
    rw [a.1,a.2] at h
    obtain ⟨sz,m,n,far⟩ := h
    refine ⟨sz,n,m,?_⟩
    rw [cost_swap,show undirected X.W (leftEnd D.π e) (rightEnd D.π e) =
      undirected X.W (rightEnd D.π e) (leftEnd D.π e) from congrArg X.W Sym2.eq_swap]
    exact far
  intro e he a ha lt
  rw [ranks,ranks] at lt
  obtain ⟨old,le⟩ := z.earlier _ (D.inc e he) _ (D.inc a ha) lt
  have m := old.2
  simp only [leftEnd,rightEnd,id_eq,orient_eq] at m le
  exact ⟨⟨(adj a ha).1,m⟩,le⟩
end
end VFTEmulators.Inter
