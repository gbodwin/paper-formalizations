import VFTEmulators.FloodMiddle
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}

def limit (R : Bag c) (k : K c) (j : J c) := zone j ∪ mid R k j
theorem keepA (R : Bag c) (k : K c) (j q : J c) : a q ∈ limit R k j := by
  by_cases eq : q = j <;> simp [limit,mid,markW,zone,As,eq]
theorem keepY (R : Bag c) (k : K c) (eq : i.1 = j.1) : y i ∈ limit R k j :=
  mem_union_left _ (mem_insert_of_mem (by exact mem_image.mpr ⟨i.2,mem_univ _,by rw [← eq]⟩))
theorem blockW {l : K c} (ne : l ≠ k) (j : J c) (R : Bag c) : w l ∈ limit R k j := by
  simp [limit,mid,markW,Ws,ne]
theorem boundedY (stay : y i ∉ mid R k j) (eq : i.1 = j.1) (h : Adj (H R s(w k,a j)) (y i) e) :
    e ∈ limit R k j := by
  have wh {l : K c} (he : w l = e) : e ∈ limit R k j := by
    subst e
    by_cases same : l = k
    · subst l
      have q := neighbors.mpr h.rev
      exact (stay (by exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_image.mpr ⟨i.2,mem_univ _,by rw [← eq]⟩,q⟩)))).elim
    exact blockW same j R
  rcases connected h.2 with g|⟨m,_,g,h1⟩|⟨m,n1,_,g,h1,h2⟩
  · obtain ⟨q,rfl,_⟩ := fromY (e1 g);exact keepA ..
  · obtain ⟨q,rfl,qeq⟩ := fromY (e1 g)
    rcases fromA (e1 h1) with ⟨n,rfl,neq⟩|⟨l,rfl⟩
    · exact keepY R k (neq.trans (qeq.symm.trans eq))
    exact wh rfl
  obtain ⟨q,rfl,_⟩ := fromY (e1 g)
  rcases fromA (e1 h1) with ⟨n,rfl,_⟩|⟨l,rfl⟩
  · obtain ⟨_,rfl,_⟩ := fromY (e1 h2);exact keepA ..
  rcases fromW (e1 h2) with ⟨n,rfl⟩|⟨l1,rfl⟩
  · exact False.elim (stay (by
      have sub : y i ∈ (X c).biUnion (nb (H R s(w k,a j))) :=
        mem_biUnion.mpr ⟨x n,by simp [X],neighbors.mpr h.rev⟩
      exact mem_union_right _ (mem_inter.mpr ⟨mem_image.mpr ⟨i.2,mem_univ _,by rw [← eq]⟩,sub⟩)))
  exact keepA ..

theorem boundedA (ok : Calm R) (h : Adj (H R s(w k,a j)) (a j) e) :
    e ∈ limit R k j := by
  rcases connected h.2 with g|⟨m,_,g,h1⟩|⟨m,n1,hit,g,h1,h2⟩
  · rcases fromA (e1 g) with ⟨i,rfl,eq⟩|⟨l,rfl⟩
    · exact keepY R k eq
    apply blockW
    rintro rfl
    rw [Sym2.eq_swap (a := a j)] at g
    exact lt_irrefl _ ((prior_mem R).mp g).2
  · rcases fromA (e1 g) with ⟨i,rfl,_⟩|⟨l,rfl⟩
    · obtain ⟨_,rfl,_⟩ := fromY (e1 h1);exact keepA ..
    rcases fromW (e1 h1) with ⟨i,rfl⟩|⟨_,rfl⟩
    · have h3 := neighbors.mpr h
      simp [limit,mid,markW,X,h3]
    exact keepA ..
  rcases fromA (e1 g) with ⟨i,rfl,eq⟩|⟨l,rfl⟩
  · obtain ⟨q,rfl,qeq⟩ := fromY (e1 h1)
    rcases fromA (e1 h2) with ⟨t1,rfl,eq1⟩|⟨l,rfl⟩
    · exact keepY R k (eq1.trans (qeq.symm.trans eq))
    exact (noMid ok (by simp [hubs,Ws]) (by simp [hubs,As]) (by simp [active,Y])
      (by simp [hubs,As]) (swap3 hit)).elim
  rcases fromW (e1 h1) with ⟨i,rfl⟩|⟨q,rfl⟩
  · obtain ⟨_,rfl⟩ := fromX (e1 h2)
    exact (noMid ok (by simp [hubs,As]) (by simp [hubs,Ws]) (by simp [active,X])
      (by simp [hubs,Ws]) hit).elim
  have eact : e ∈ active c := by
    rcases fromA (e1 h2) with ⟨_,rfl,_⟩|⟨_,rfl⟩ <;> simp [active,hubs,Y,Ws]
  exact (noEnd ok (by simp [hubs,As]) (by simp [hubs,Ws]) (by simp [hubs,As]) eact hit).elim

end
end VFTEmulators.Overflow
