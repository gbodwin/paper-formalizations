import VFTEmulators.OnlineLength
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d j : ℕ}
  (X : Input V) (f k b : ℕ) (base : PathCoins V d) (c : Slice V d j)

abbrev Code (V : Type) := Graph V × Finset (Sym2 V × Finset V)
def prior (X : Input V) (C : Code V) (e : Sym2 V) :=
  C.1.filter fun a => X.rank a < X.rank e

/-- This predicate reads only the code and the fixed input. -/
def screen (X : Input V) (k : ℕ) (C : Code V) (a : Sym2 V) (x y : V) :=
  ∃ e F, (e,F) ∈ C.2 ∧ X.rank a < X.rank e ∧
    (x,y) ∈ useful X.G (prior X C e) (undirected X.W) (2*k-1) F
      (orientation e).1 (orientation e).2

def accurate (C : Code V) :=
  ∀ e F, (e,F) ∈ C.2 → e ∈ X.G ∧ demand X f k b base c e F ∧
    prior X C e ⊆ (before X f k b base c e).2

theorem carry {e : Sym2 V} (he : e ∈ X.G) (i : Idx V j) (lt : X.rank i.1 < X.rank e)
    (ok : ∃ F, demand X f k b base c i.1 F)
    {x y : V} (ne : x ≠ y)
    (path : completed b k ((before X f k b base c i.1).1 ++ [i.1]) i.1 i.2.toList x y)
    (hit : (c i).val = 0) : s(x,y) ∈ (before X f k b base c e).2 := by
  obtain ⟨t,H,_,_,past,_⟩ := X.splitAt he
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ((past i.1).mp lt)
  have cut : X.past i.1 = l := by
    rw [eq,List.append_assoc,List.cons_append] at H
    have nd : X.order.Nodup := (ordered X.G X.W).2.1
    rw [H] at nd
    have out : i.1 ∉ l := fun m => (List.nodup_append.mp nd).2.2 i.1 m _ (by simp) rfl
    simp [Input.past,Input.rank,H,List.idxOf_append_of_notMem out]
  subst l
  have E : before X f k b base c e =
      r.foldl (move X f k b base c)
        (move X f k b base c (before X f k b base c i.1) i.1) := by
    simp [before,eq,List.foldl_append]
  rw [E]
  apply run_inc
  unfold move step
  dsimp only
  unfold demand at ok
  rw [dite_eq_left ok]
  apply mem_union_right
  apply mem_image.mpr
  refine ⟨(x,y),?_,rfl⟩
  simp only [mem_filter,mem_univ,true_and,orient_eq]
  refine ⟨ne,i.2.toList,path,?_⟩
  obtain ⟨a,p,hp⟩ := i
  unfold plug
  rw [dite_eq_left (show (List.Vector.toList (⟨p,hp⟩ : List.Vector V (j+2))).length = j+2 from hp)]
  exact hit

theorem screened (C : Code V) (ok : accurate X f k b base c C)
    {i : Idx V j} (h : i ∈ offer X f k b base c (screen X k C)) :
    (c i).val ≠ 0 := by
  obtain ⟨_,_,yes,x,y,ne,path,e,F,mark,lt,u⟩ := mem_filter.mp h
  obtain ⟨he,far,sub⟩ := ok e F mark
  intro hit
  have old := carry X f k b base c he i lt yes ne path hit
  have easy := (useful_iff.mp (useful_mono sub u)).2
  dsimp only at easy
  rw [insert_eq_of_mem old] at easy
  exact far.2.2.2.not_ge easy

def exposed (codes : Finset (Code V)) (r : ℕ) :=
  univ.filter fun c : Slice V d j =>
    ∃ C ∈ codes, accurate X f k b base c C ∧
      d^j*r ≤ (offer X f k b base c (screen X k C)).card

/-- Uniform over codes chosen after seeing the run, conditionally on any
fixed values of the independent coordinates at all other lengths. -/
theorem recordTail (hd : 0 < d) (codes : Finset (Code V)) (r : ℕ) :
    2^r*(exposed (j := j) X f k b base codes r).card ≤
      codes.card * Fintype.card (Slice V d j) := by
  let miss := fun C => Bet.misses (fun c : Slice V d j =>
    offer X f k b base c (screen X k C)) r
  have inc : exposed (j := j) X f k b base codes r ⊆ codes.biUnion miss := by
    intro c hc
    obtain ⟨_,C,m,a,sz⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨C,m,mem_filter.mpr ⟨mem_univ _,sz,
      fun _ h => screened X f k b base c C a h⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun C _ =>
    Bet.low (predictable X f k b base (screen X k C)) (pow_pos hd _) _
end
end VFTEmulators.Length
