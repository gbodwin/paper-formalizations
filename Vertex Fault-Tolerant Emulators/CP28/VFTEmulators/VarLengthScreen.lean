import VFTEmulators.VarOnlineLength
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] [protocol : PathRule V] {d j : ℕ}
  (X : Input V) (f k b : ℕ) (base : PathCoins V d) (c : Slice V d j)

def var_accurate (C : Code V) :=
  ∀ e F, (e,F) ∈ C.2 → e ∈ X.G ∧ var_demand X f k b base c e F ∧
    prior X C e ⊆ (var_before X f k b base c e).2

theorem var_carry {e : Sym2 V} (he : e ∈ X.G) (i : Idx V j) (lt : X.rank i.1 < X.rank e)
    (ok : ∃ F, var_demand X f k b base c i.1 F)
    {x y : V} (ne : x ≠ y)
    (path : completed b k ((var_before X f k b base c i.1).1 ++ [i.1]) i.1 i.2.toList x y)
    (sel : protocol.accepts i.2.toList x y)
    (hit : (c i).val = 0) : s(x,y) ∈ (var_before X f k b base c e).2 := by
  obtain ⟨t,H,_,_,past,_⟩ := X.splitAt he
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ((past i.1).mp lt)
  have cut : X.past i.1 = l := by
    rw [eq,List.append_assoc,List.cons_append] at H
    have nd : X.order.Nodup := (ordered X.G X.W).2.1
    rw [H] at nd
    have out : i.1 ∉ l := fun m => (List.nodup_append.mp nd).2.2 i.1 m _ (by simp) rfl
    simp [Input.past,Input.rank,H,List.idxOf_append_of_notMem out]
  subst l
  have E : var_before X f k b base c e =
      r.foldl (var_move X f k b base c)
        (var_move X f k b base c (var_before X f k b base c i.1) i.1) := by
    simp [var_before,eq,List.foldl_append]
  rw [E]
  apply run_inc
  unfold var_move step
  dsimp only
  unfold var_demand at ok
  rw [dite_eq_left ok]
  apply mem_union_right
  apply mem_image.mpr
  refine ⟨(x,y),?_,rfl⟩
  simp only [mem_filter,mem_univ,true_and,orient_eq]
  refine ⟨ne,i.2.toList,path,sel,?_⟩
  obtain ⟨a,p,hp⟩ := i
  unfold plug
  rw [dite_eq_left (show (List.Vector.toList (⟨p,hp⟩ : List.Vector V (j+2))).length = j+2 from hp)]
  exact hit

theorem var_screened (C : Code V) (ok : var_accurate X f k b base c C)
    {i : Idx V j} (h : i ∈ var_offer X f k b base c (screen X k C)) :
    (c i).val ≠ 0 := by
  obtain ⟨_,_,yes,x,y,ne,path,sel,e,F,mark,lt,u⟩ := mem_filter.mp h
  obtain ⟨he,far,var_sub⟩ := ok e F mark
  intro hit
  have old := var_carry X f k b base c he i lt yes ne path sel hit
  have easy := (useful_iff.mp (useful_mono var_sub u)).2
  dsimp only at easy
  rw [insert_eq_of_mem old] at easy
  exact far.2.2.2.not_ge easy

def var_exposed (codes : Finset (Code V)) (r : ℕ) :=
  univ.filter fun c : Slice V d j =>
    ∃ C ∈ codes, var_accurate X f k b base c C ∧
      d^j*r ≤ (var_offer X f k b base c (screen X k C)).card

/-- Uniform over codes chosen after seeing the run, conditionally on any
fixed values of the independent coordinates at all other lengths. -/
theorem var_recordTail (hd : 0 < d) (codes : Finset (Code V)) (r : ℕ) :
    2^r*(var_exposed (j := j) X f k b base codes r).card ≤
      codes.card * Fintype.card (Slice V d j) := by
  let miss := fun C => Bet.misses (fun c : Slice V d j =>
    var_offer X f k b base c (screen X k C)) r
  have inc : var_exposed (j := j) X f k b base codes r ⊆ codes.biUnion miss := by
    intro c hc
    obtain ⟨_,C,m,a,sz⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨C,m,mem_filter.mpr ⟨mem_univ _,sz,
      fun _ h => var_screened X f k b base c C a h⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun C _ =>
    Bet.low (var_predictable X f k b base (screen X k C)) (pow_pos hd _) _
end
end VFTEmulators.Length
