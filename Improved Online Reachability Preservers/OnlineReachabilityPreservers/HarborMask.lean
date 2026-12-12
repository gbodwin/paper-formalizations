import OnlineReachabilityPreservers.HarborClip

/-! A separate marker distinguishes the middle and last vertex.
The external path may be absent in the clipped rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Harbor
open Finset Ledger
local notation "Before" => SourceAudit.BeforeIn
variable {p h : ℕ} {V : Type*} [DecidableEq V] {rows kept : Fin p → List V}
  {i j c : Fin p} {x y z : V} {B : Finset (Fin p)} {S : Finset V}

def lit (i j c : Fin p) (y z : V) :=
  ({i,j,c} : Finset _).disjSum (({y,z} : Finset _).disjSum {y})

def dark (B : Finset (Fin p)) (S : Finset V) (z : V) := B.disjSum (S.disjSum {z})

theorem cost (a : B.card ≤ h) (b : S.card ≤ h) :
    (lit i j c y z ∪ dark B S z).card ≤ 2*h+7 := by
  apply (card_union_le ..).trans
  simp only [lit,dark,card_disjSum,card_singleton]
  have one := card_insert_le i ({j,c} : Finset _)
  have two := card_insert_le j ({c} : Finset _)
  have three := card_insert_le y ({z} : Finset _)
  simp only [card_singleton] at two three
  omega

theorem apart (a : i ∉ B) (b : j ∉ B) (d : c ∉ B) (e : y ∉ S) (g : z ∉ S) (ne : y ≠ z) :
    Disjoint (lit i j c y z) (dark B S z) := by
  apply disjoint_left.mpr
  rintro (r|u|v) m n <;>
    simp only [lit,dark,inl_mem_disjSum,inr_mem_disjSum,mem_insert,mem_singleton] at m n
  · rcases m with rfl|rfl|rfl <;> contradiction
  · rcases m with rfl|rfl <;> contradiction
  exact ne (m.symm.trans n)

theorem record (xy : Before kept i x y) (yz : Before kept j y z)
    (ij : i < j) (clear : Arc.Clear kept i j y)
    (cj : c < j) (ci : c ≠ i) (on : z ∈ rows c) (ext : Arc.Clear rows c j z)
    {l} (rev : Guarded kept (fun _ u => u ∈ S) y x l) (nd : l.Nodup)
    (len : l.length ≤ h) (sub : ∀ r ∈ l, r ∈ B)
    {f} (see : See f (lit i j c y z) (dark B S z)) :
    Record rows kept (f ∘ Sum.inl) (fun u => f (.inr (.inl u))) (fun u => f (.inr (.inr u)))
      h i j c x y z := by
  have path : Guarded kept (fun _ u => f (.inr (.inl u)) = 0) y x l :=
    rev.mono (fun _ _ _ s => s) (fun _ _ m => see.2 _ (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr m)))
  have off (r) (m : r ∈ l) : f (.inl r) = 0 := see.2 _ (inl_mem_disjSum.mpr (sub r m))
  refine ⟨⟨xy,yz,ij,clear,?_,?_,?_,?_,x,l,.inl rfl,path,nd,len,off⟩,
    ⟨l,path,nd,len,off⟩,cj,ci,on,ext,?_,?_,?_⟩
  all_goals try simp only [Function.comp_apply]
  all_goals first | exact see.1 _ (by simp [lit]) | exact see.2 _ (by simp [dark])

end OnlineReachabilityPreservers.Detour.Harbor
