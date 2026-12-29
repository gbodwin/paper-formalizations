import WeightedAdditive.Certificates
open Finset
open scoped Classical
noncomputable section
namespace WA.LongExample
inductive N (q b : ℕ) where
  | v (i : Fin (q+2))
  | leaf (i : Fin (q+2)) (j : Fin (q^2))
  | root (x : Bool) (i : Fin b)
deriving Fintype

open N
variable {q b : ℕ}
local notation "I" => Fin (q+2)
local notation "U" => N q b
local notation "s₀" => v (0 : Fin (q+2))
local notation "t₀" => v (Fin.last (q+1))

inductive Keep : U → U → Prop where
  | leafE (i : I) (j : Fin (q^2)) : Keep (v i) (leaf i j)
  | attach (x : Bool) (i : Fin b) : Keep s₀ (root x i)
  | cliqueE (x y : Bool) (i j : Fin b) (h : (x,i) ≠ (y,j)) : Keep (root x i) (root y j)

inductive Lost : U → U → Prop where
  | step (i j : I) (h : i.val+1 = j.val) : Lost (v i) (v j)

def base (q b : ℕ) := undirected (@Keep q b)
def graph (q b : ℕ) : Graph (N q b) where
  E := undirected (fun x y => Keep x y ∨ Lost x y)
  w := fun _ => 1
  W := 1
  nonneg := zero_le_one
  pos := fun _ _ => zero_lt_one
  bound := fun _ _ => le_rfl

local notation "G" => graph q b
local notation "H" => base q b

theorem card : Fintype.card U = (q+2)*(q^2+1)+2*b := by
  let equiv : U ≃ I ⊕ ((I × Fin (q^2)) ⊕ (Bool × Fin b)) := {
    toFun := fun x => match x with
      | v i => .inl i
      | leaf i j => .inr (.inl (i,j))
      | root x i => .inr (.inr (x,i))
    invFun := fun x => match x with
      | .inl i => v i
      | .inr (.inl (i,j)) => leaf i j
      | .inr (.inr (x,i)) => root x i
    left_inv := by intro x; cases x <;> rfl
    right_inv := by rintro (i|⟨i,j⟩|⟨x,i⟩) <;> rfl }
  rw [Fintype.card_congr equiv]
  simp
  ring

theorem sub : H ⊆ (G).E :=
  every_edge fun _ _ h => mem_undirected.mpr (.inl (.inl h))

theorem init : ∃ F ⊆ H, Initialized G F (q^2) := by
  choose R inc sz opt using fun x : U => cheapest (fun _ => (1:ℝ)) (nbr H x) (q^2)
  have deg (i : I) : q^2 ≤ #(nbr H (v i)) := by
    have inj : Function.Injective (@leaf q b i) := fun _ _ h => by simpa using h
    have incl : univ.image (leaf i) ⊆ nbr H (v i) := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_nbr.mpr (mem_undirected.mpr (.inl (.leafE i j)))
    simpa [card_image_of_injective _ inj] using card_le_card incl
  have full (i : I) : #(R (v i)) = q^2 := by
    by_cases h : nbr H (v i) ⊆ R (v i)
    · exact le_antisymm (sz _) ((deg i).trans (card_le_card h))
    obtain ⟨y,hy,ne⟩ := not_subset.mp h
    exact (opt _ _ hy ne).1
  let F := univ.biUnion fun x => (R x).image fun y => s(x,y)
  refine ⟨F,?_,R,?_,rfl⟩
  · intro e he
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    exact mem_nbr.mp (inc u hw)
  intro u
  refine ⟨fun y hy => mem_nbr.mpr (sub (mem_nbr.mp (inc _ hy))),sz _,?_⟩
  intro w hw ne
  refine ⟨?_,fun _ _ => le_rfl⟩
  rcases mem_undirected.mp (mem_nbr.mp hw) with (e|e)|(e|e)
  · exact (opt _ _ (mem_nbr.mpr (mem_undirected.mpr (.inl e))) ne).1
  · cases e; exact full _
  · exact (opt _ _ (mem_nbr.mpr (mem_undirected.mpr (.inr e))) ne).1
  cases e; exact full _

def label : U → ℕ
  | v i | leaf i _ => i.val
  | root _ _ => 0

theorem long {F A : Ed U} {Z : Finset U} {x y : U} {a : ℝ} {i : ℕ}
    (hf : F ⊆ H) (p : Path G F x y a i A Z) : label y ≤ label x + i := by
  induction p with
  | nil => simp
  | @step u w t a j A Z e p ih =>
    have step : label w ≤ label u + miss F s(u,w) := by
      unfold miss
      split
      · next h =>
          rcases mem_undirected.mp (hf h) with h|h <;> cases h <;> simp [label]
      rcases mem_undirected.mp e with (h|h)|(h|h) <;> cases h <;> simp [label] <;> omega
    omega

theorem length {F A : Ed U} {Z : Finset U} {x y : U} {a : ℝ} {i : ℕ}
    (p : Path G F x y a i A Z) : (i:ℝ) ≤ a := by
  induction p with
  | nil => simp
  | step e p ih =>
    rw [Nat.cast_add]
    exact add_le_add (by unfold miss; split <;> simp [graph]) ih

theorem prefixPath (i : I) : Can G (G).E s₀ (v i) (i.val:ℝ) := by
  induction i using Fin.induction with
  | zero => simpa using Can.refl G (G).E s₀
  | succ i ih =>
    have e : s(v i.castSucc,v i.succ) ∈ (G).E := mem_undirected.mpr (.inl (.inr (.step _ _ rfl)))
    simpa [graph] using ih.add (Can.edge e e)

theorem connected : Connected G := by
  have aux (x : U) : ∃ a, Can G (G).E s₀ x a := by
    cases x with
    | v i => exact ⟨_,prefixPath i⟩
    | root x i =>
      have h := sub (mem_undirected.mpr (.inl (Keep.attach (q := q) x i)))
      exact ⟨_,Can.edge h h⟩
    | leaf i j =>
      have h := sub (b := b) (mem_undirected.mpr (.inl (Keep.leafE i j)))
      exact ⟨_,(prefixPath i).add (Can.edge h h)⟩
  intro x y
  obtain ⟨_,p⟩ := aux x
  obtain ⟨_,r⟩ := aux y
  exact ⟨_,p.rev.add r⟩

theorem distance : dist G s₀ t₀ = (q:ℝ)+1 := by
  apply le_antisymm
  · simpa using (prefixPath (b := b) (Fin.last (q+1))).lower
  obtain ⟨i,_,_,p⟩ := geodesic H (connected s₀ t₀)
  have h := long (Subset.refl H) p
  simp [label] at h
  exact le_trans (by exact_mod_cast h) (length p)


end WA.LongExample
