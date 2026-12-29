import SubsetFT.Padding
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}


structure Box (n g : Nat) where
  G : Rel n
  S : Hit.V n
  T : Hit.V n
  d : Fin n → Fin n → Nat
  ns : S ≠ []
  nt : T ≠ []
  opt : ∀ u, u ∈ S → ∀ v, v ∈ T → Best G (unit n) u v (d u v)
  gap : ∀ u, u ∈ S → ∀ v, v ∈ T → ∀ x, x ∈ S → ∀ y, y ∈ T → d u v ≤ d x y + g

namespace Box
variable {F : Box n g} {m : Nat}
def forces (F : Box n g) (dir : Bool) (m : Nat) :=
  ∀ H, Sub H F.G → (∀ u, u ∈ F.S → ∀ v, v ∈ F.T → Within H (unit n) u v (F.d u v)) →
    AtLeast dir H m

theorem enumerate {α : Type} [DecidableEq α] (l : Hit.V n) (p : l ≠ [])
    (xs : List α) (nd : xs.Nodup) (le : l.length ≤ xs.length) :
    ∃ f : α → Fin n, (∀ i, f i ∈ l) ∧ ∀ v, v ∈ l → ∃ i, f i = v := by
  let f := fun i => if h : xs.idxOf i < l.length then l[xs.idxOf i] else l[0]'(List.length_pos_iff.mpr p)
  refine ⟨f,?_,?_⟩
  · intro i
    unfold f
    split <;> exact List.getElem_mem _
  intro v hv
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem hv
  have e : i < xs.length := by omega
  exact ⟨xs[i],by simp [f,nd.idxOf_getElem i e,h]⟩

theorem enumerate1 {l : Hit.V n} (p : l ≠ []) (le : l.length ≤ a) :
    ∃ f : Fin a → Fin n, (∀ i, f i ∈ l) ∧ ∀ v, v ∈ l → ∃ i, f i = v :=
  enumerate l p _ (List.nodup_finRange _) (by simpa)

theorem cross_nd (a b : Nat) : (cross (List.finRange a) (List.finRange b)).Nodup := by
  unfold cross List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    exact fun h e => h (congrArg Prod.snd e)
  · apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b h e he f hf eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact h (congrArg Prod.fst eq)

theorem enumerate2 {l : Hit.V n} (p : l ≠ []) (le : l.length ≤ a*b) :
    ∃ f : Fin a → Fin b → Fin n, (∀ i j, f i j ∈ l) ∧ ∀ v, v ∈ l → ∃ i j, f i j = v := by
  obtain ⟨f,h,k⟩ := enumerate l p (cross (List.finRange a) (List.finRange b))
    (cross_nd a b) (by simpa [cross_len])
  refine ⟨fun i j => f (i,j),fun _ _ => h _,?_⟩
  intro v hv
  obtain ⟨⟨i,j⟩,e⟩ := k _ hv
  exact ⟨i,j,e⟩

theorem index (F : Box n g) (shape : Shape dir F.G)
    (sa : F.S.length ≤ a) (tb : F.T.length ≤ a*b) (hard : F.forces dir m) :
    ∃ I : Family n a b g dir, I.forces m := by
  obtain ⟨s,hs,cs⟩ := enumerate1 F.ns sa
  obtain ⟨t,ht,ct⟩ := enumerate2 F.nt tb
  have := List.length_pos_iff.mpr F.ns
  have := List.length_pos_iff.mpr F.nt
  have pos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at tb
    omega
  let I : Family n a b g dir :=
    ⟨F.G,shape,s,t,fun i r j => F.d (s i) (t r j),by omega,pos,
      fun _ _ _ => F.opt _ (hs _) _ (ht _ _),
      fun _ _ _ _ _ _ => F.gap _ (hs _) _ (ht _ _) _ (hs _) _ (ht _ _)⟩
  refine ⟨I,?_⟩
  intro H sub z
  apply hard H sub
  intro x hx y hy
  obtain ⟨i,rfl⟩ := cs x hx
  obtain ⟨r,j,rfl⟩ := ct y hy
  exact z i r j

theorem square (F : Box n g) (sa : F.S.length ≤ a) (ta : F.T.length ≤ a)
    (ga : g ≤ a) (hard : F.forces true m) : ∃ I : Transfer.Hard n a, I.forces m := by
  obtain ⟨s,hs,cs⟩ := enumerate1 F.ns sa
  obtain ⟨t,ht,ct⟩ := enumerate1 F.nt ta
  let I : Transfer.Hard n a :=
    ⟨F.G,s,t,fun i j => F.d (s i) (t j),Nat.lt_of_lt_of_le (List.length_pos_iff.mpr F.ns) sa,
      fun _ _ => F.opt _ (hs _) _ (ht _),
      fun _ _ _ _ => Nat.le_trans (F.gap _ (hs _) _ (ht _) _ (hs _) _ (ht _)) (Nat.add_le_add_left ga _)⟩
  refine ⟨I,?_⟩
  intro H sub z
  apply hard H sub
  intro x hx y hy
  obtain ⟨i,rfl⟩ := cs x hx
  obtain ⟨j,rfl⟩ := ct y hy
  exact z i j
end Box
end SubsetFT.Attach
