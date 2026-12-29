import WeightedAdditive.TwinInit
import WeightedAdditive.Center
import WeightedAdditive.TwinPath
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "G" => graph m d k
local notation "H" => kept m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

theorem unchanged (j : Fin k) (u : U) : Can G H (z j) u (dist G (z j) u) := by
  obtain ⟨_,q⟩ := allReach j u
  obtain ⟨i,A,Z,p⟩ := geodesic H ⟨_,q.mono subset⟩
  by_cases hi : i = 0
  · subst i
    exact p.zero
  obtain ⟨w,v,b,c,_,_,e,ne,pre,post,eq,_,_⟩ := p.rev.first (by omega)
  have miss := missing e ne
  have bound := potential central centralG post.rev
  rw [(ends j miss.symm).1] at bound
  change 3*W ≤ 0+c at bound
  exact ((ends j miss).2.add pre.rev).weaken (by linarith [(G).pos _ e])

theorem centerNear (j : Fin k) (u : U) : near G H (z j) u := by
  have old : ∃ w, Keep u w ∨ Keep w u := by
    cases u with
    | s => exact ⟨_,.inr .as'⟩
    | t => exact ⟨_,.inr .bt⟩
    | a => exact ⟨_,.inl .as'⟩
    | b => exact ⟨_,.inl .bt⟩
    | l => exact ⟨_,.inr .al⟩
    | r => exact ⟨_,.inr .br⟩
    | v i => exact ⟨_,.inr (.hv i)⟩
    | x i o => exact ⟨_,.inl (.xv i o)⟩
    | c i => exact ⟨_,.inr (.ac i)⟩
    | e i => exact ⟨_,.inr (.be i)⟩
    | g i => exact ⟨_,.inr (.hg i)⟩
    | h i => exact ⟨_,.inl (.hg i)⟩
    | sl i => exact ⟨_,.inl (.ls i)⟩
    | tl i => exact ⟨_,.inl (.lt i)⟩
    | z i => exact ⟨_,.inl (.zl i)⟩
  obtain ⟨w,hw⟩ := old
  exact ⟨w,mem_undirected.mpr hw,unchanged j w⟩

def sources (m d k : ℕ) : Finset (N m d k) := insert s (insert t (univ.image z))

theorem sizeS : #(sources m d k) = k+2 := by
  have inj : Function.Injective (@z m d k) := fun _ _ h => by simpa using h
  rw [sources,card_insert_of_notMem (by simp),card_insert_of_notMem (by simp),
    card_image_of_injective _ inj,card_univ,Fintype.card_fin]

def rest (m d k : ℕ) : Finset (N m d k) :=
  {s,t,a,b,l,r} ∪ univ.image v ∪ univ.image c ∪ univ.image e ∪
    univ.image g ∪ univ.image h ∪ univ.image sl ∪ univ.image tl

theorem smallRest : #(rest m d k) ≤ 6+5*(m+1)+2*d := by
  have aux {α : Type} [Fintype α] (T : Finset U) (f : α → U) :
      #(T ∪ univ.image f) ≤ #T + Fintype.card α :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans card_univ.le) _)
  unfold rest
  have h0 := aux (({s,t,a,b,l,r} : Finset U)) v
  have h1 := aux (({s,t,a,b,l,r} : Finset U) ∪ univ.image v) c
  have h2 := aux (({s,t,a,b,l,r} : Finset U) ∪ univ.image v ∪ univ.image c) e
  have h3 := aux (({s,t,a,b,l,r} : Finset U) ∪ univ.image v ∪ univ.image c ∪ univ.image e) g
  have h4 := aux (({s,t,a,b,l,r} : Finset U) ∪ univ.image v ∪ univ.image c ∪ univ.image e ∪ univ.image g) h
  have h5 := aux (({s,t,a,b,l,r} : Finset U) ∪ univ.image v ∪ univ.image c ∪ univ.image e ∪ univ.image g ∪ univ.image h) sl
  have h6 := aux (({s,t,a,b,l,r} : Finset U) ∪ univ.image v ∪ univ.image c ∪ univ.image e ∪ univ.image g ∪ univ.image h ∪ univ.image sl) tl
  simp only [Fintype.card_fin] at *
  have base : #({s,t,a,b,l,r} : Finset U) = 6 := by simp
  omega

theorem classified (w : U) : w ∈ rest m d k ∨ (∃ i j, w = x i j) ∨ ∃ j, w = z j := by
  cases w with
  | x i j => exact .inr (.inl ⟨i,j,rfl⟩)
  | z j => exact .inr (.inr ⟨j,rfl⟩)
  | _ => left; simp [rest]

theorem count (A : Ed U) :
    #(fresh G H (H ∪ A) (sources m d k)) ≤ 2*(6+5*(m+1)+2*d) := by
  have sub : fresh G H (H ∪ A) (sources m d k) ⊆ ({s,t} : Finset U) ×ˢ rest m d k := by
    rintro ⟨u,w⟩ h
    obtain ⟨hs,_,no⟩ := mem_filter.mp h
    have src := (mem_product.mp hs).1
    simp only [sources,mem_insert,mem_image,mem_univ,true_and] at src
    rcases src with rfl|rfl|⟨j,rfl⟩
    · refine mem_product.mpr ⟨by simp,?_⟩
      rcases classified w with h|⟨i,j,rfl⟩|⟨j,rfl⟩
      · exact h
      · exact (no (leftNear i j)).elim
      exact (no (leftZ j)).elim
    · refine mem_product.mpr ⟨by simp,?_⟩
      rcases classified w with h|⟨i,j,rfl⟩|⟨j,rfl⟩
      · exact h
      · exact (no (rightNear i j)).elim
      exact (no (rightZ j)).elim
    exact (no (centerNear j w)).elim
  apply (card_le_card sub).trans
  rw [card_product,show #({s,t} : Finset U)=2 by simp]
  exact Nat.mul_le_mul_left _ smallRest


end WA.NearExample
