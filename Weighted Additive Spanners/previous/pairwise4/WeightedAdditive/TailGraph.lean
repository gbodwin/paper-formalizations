import WeightedAdditive.ExactCost
open Finset
open scoped Classical
noncomputable section
namespace WA.TailExample
inductive N (m : ℕ) where
  | u (i : Fin (m+1))
  | v (i : Fin (m+1))
  | tip (i : Fin (m+1)) (j : Fin (m+2))
  | hub (j : Fin (m+1))
  | extra
deriving Fintype

open N
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m

inductive Keep : U → U → Prop where
  | spoke (i j : I) : Keep (u i) (hub j)
  | first : Keep (u 0) extra
  | sep (i j : I) (eq : j.val+1=i.val) : Keep (u i) (v j)
  | leaf (i : I) (j : Fin (m+2)) : Keep (tip i j) (v i)

inductive Lost : U → U → Prop where
  | path (i : I) : Lost (u i) (v i)

def D (i : I) : ℝ := 3^i.val

def len : U → U → ℝ
  | v i, u _ | u _, v i => D i
  | v i, tip _ _ | tip _ _, v i => D i
  | u i, hub _ | hub _, u i => D i
  | _, _ => 1

theorem sym (x y : U) : len x y = len y x := by cases x <;> cases y <;> rfl

theorem dp (i : I) : 0 < D i := by unfold D; positivity
theorem up (i : I) : D i ≤ (3:ℝ)^m :=
  pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)

theorem bounds {x y : U} (h : Keep x y ∨ Lost x y) :
    0 < len x y ∧ len x y ≤ (3:ℝ)^m := by
  rcases h with h|h <;> cases h <;>
    first | exact ⟨dp _,up _⟩ | exact ⟨zero_lt_one,one_le_pow₀ (by norm_num)⟩

def kept (m : ℕ) := undirected (@Keep m)
def graph (m : ℕ) : Graph (N m) where
  E := undirected (fun x y => Keep x y ∨ Lost x y)
  w := Sym2.lift ⟨len,sym⟩
  W := (3:ℝ)^m
  nonneg := by positivity
  pos := every_edge fun _ _ h => (bounds h).1
  bound := every_edge fun _ _ h => (bounds h).2

local notation "G" => graph m
local notation "H" => kept m

theorem sub : H ⊆ (G).E :=
  every_edge fun _ _ h => mem_undirected.mpr (.inl (.inl h))

theorem omitted (i : I) : s(u i,v i) ∉ H := by
  intro h
  rcases mem_undirected.mp h with h|h
  · cases h with | sep _ _ eq => omega
  cases h

def prev (i : I) : U :=
  if i.val = 0 then extra else v ⟨i.val-1,by omega⟩

theorem prevEdge (i : I) : Keep (u i) (prev i) ∧ len (u i) (prev i) ≤ D i := by
  unfold prev
  split
  · next eq =>
      have h : i = 0 := Fin.ext eq
      subst i
      exact ⟨.first,by simp [len,D]⟩
  · exact ⟨.sep _ _ (by simp; omega),pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)⟩

def pool (i : I) : Finset U := insert (prev i) (univ.image hub)

theorem poolSize (i : I) : #(pool i) = m+2 := by
  have inj : Function.Injective (@hub m) := fun _ _ h => by simpa using h
  rw [pool,card_insert_of_notMem,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  unfold prev
  split <;> simp

theorem neighbors (i : I) : nbr H (u i) ⊆ pool i := by
  intro y hy
  rcases mem_undirected.mp (mem_nbr.mp hy) with h|h
  · cases h with
    | spoke => simp [pool]
    | first => simp [pool,prev]
    | sep i j eq =>
      have q : prev i = v j := by
        unfold prev
        rw [ite_eq_right (by omega)]
        congr 1
        exact Fin.ext (by simp; omega)
      rw [← q]
      exact mem_insert_self ..
  cases h

theorem light : Light G H (m+2) := by
  refine ⟨sub,?_⟩
  intro x y h ne
  rcases mem_undirected.mp h with (h|h)|(h|h)
  · exact (ne (mem_undirected.mpr (.inl h))).elim
  · cases h with
    | path i =>
      refine ⟨pool i,poolSize i,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨mem_undirected.mpr (.inl (prevEdge i).1),(prevEdge i).2⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact ⟨mem_undirected.mpr (.inl (.spoke i j)),le_rfl⟩
  · exact (ne (mem_undirected.mpr (.inr h))).elim
  cases h with
  | path i =>
    have inj : Function.Injective (tip i) := fun _ _ h => by simpa using h
    refine ⟨univ.image (tip i),by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨mem_undirected.mpr (.inr (.leaf i j)),le_rfl⟩

theorem init : Initialized G H (m+2) := by
  apply initialized light
  have few (i : I) := (card_le_card (neighbors i)).trans (poolSize i).le
  intro x y h
  cases h with
  | spoke => exact few _
  | first => exact few _
  | sep => exact few _
  | leaf i j =>
    have inc : nbr H (tip i j) ⊆ {v i} := by
      intro y hy
      rcases mem_undirected.mp (mem_nbr.mp hy) with h|h <;> cases h
      exact mem_singleton_self _
    exact (card_le_card inc).trans (by simp)


end WA.TailExample
