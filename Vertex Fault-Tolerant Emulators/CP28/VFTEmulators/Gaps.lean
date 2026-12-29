import VFTEmulators.Labels
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}
variable [DecidableEq V] [DecidableEq B] [Fintype B]
  {K : Word B → Prop} {uv : V × V} {s : Finset (Tag S k)} {f R L : ℕ}
local notation "A" => scale k R L


def Bound (K : Word B → Prop) (f R L j : ℕ) :=
  ∀ u uv s, density f R L s * (group D K u j uv s).card ≤ 2*Q (scale k R L) f u j

theorem fixedGap (ih : ∀ i < j, Bound D K f R L i) (non : s.Nonempty) :
    density f R L s * (group D K u j uv s).card ≤ 2*Q A f u j := by
  obtain ⟨a,ha,low⟩ := s.exists_min_image (fun x => x.1.val) non
  by_cases ne : (group D K u j uv s).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨p,hp⟩ := ne
  obtain ⟨len,_,_,inc⟩ := (group_iff D).mp hp
  obtain ⟨l,e,r,rfl,eg,ea,atA,phase⟩ := occurrence D (inc ha)
  rw [List.length_append,List.length_cons] at len
  subst j
  let left := fun z : Bool => group D K (u+r.length+1) l.length
    (uv.1,D.π (directed e z).1) (s.erase a)
  let right := fun z : Bool => group D K u r.length
    (D.π (directed e z).2,uv.2) ∅
  let join := fun z : Bool => ((left z) ×ˢ (right z)).image
    (fun t => t.1 ++ e :: t.2)
  have sub : group D K u (l.length+(r.length+1)) uv s ⊆ univ.biUnion join := by
    intro q hq
    obtain ⟨size,seg,ep,all⟩ := (group_iff D).mp hq
    obtain ⟨x,g,y,rfl,gm,ga,pos,_⟩ := occurrence D (all ha)
    have eq := D.unique gm eg (ga.trans ea.symm)
    subst g
    rw [List.length_append,List.length_cons] at size
    have yl : y.length = r.length := by omega
    obtain ⟨v,w,t,uvEq⟩ := ep
    obtain ⟨i,b,tl,ee,_,tr⟩ := t.splitAt
    obtain ⟨z,dir⟩ := dir_pair i b
    rw [← ee] at dir
    obtain ⟨cl,cr⟩ := cut D seg
    rw [yl] at cl
    refine mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨?_,?_⟩,rfl⟩⟩
    · unfold left
      rw [dir,← uvEq]
      refine (group_iff D).mpr ⟨by dsimp;omega,cl,⟨v,i,tl,rfl⟩,?_⟩
      intro c mc
      obtain ⟨neq,hc⟩ := mem_erase.mp mc
      have lt := lt_of_le_of_ne (low c hc) (fun eq => neq (uniquePos D (all hc) (all ha)
        (Fin.ext eq.symm)))
      rw [← yl]
      exact moreLeft D (all hc) (by omega)
    unfold right
    rw [dir,← uvEq]
    exact (group_iff D).mpr ⟨yl,cr,⟨b,w,tr,rfl⟩,empty_subset _⟩
  have den : density f R L s = (8*k*Record.cost f R L a)*density f R L (s.erase a) := by
    unfold density
    rw [← mul_prod_erase _ _ ha,← card_erase_add_one ha,pow_succ]
    ring
  have per (z : Bool) : density f R L s * (join z).card ≤ Q A f u (l.length+(r.length+1)) := by
    refine (Nat.mul_le_mul_left _ card_image_le).trans ?_
    rw [card_product,den,splitQ f R L u l.length r.length a atA phase]
    have x : density f R L (s.erase a)*(left z).card ≤ 2*Q A f (u+r.length+1) l.length :=
      ih _ (by omega) _ _ _
    have y : density f R L (∅ : Finset (Tag S k))*(right z).card ≤ 2*Q A f u r.length :=
      ih _ (by omega) _ _ _
    simp only [density,card_empty,pow_zero,prod_empty,mul_one,one_mul] at y
    convert Nat.mul_le_mul_left (8*k*Record.cost f R L a) (Nat.mul_le_mul x y) using 1 <;> ring
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  simpa using sum_le_sum (s := univ) (fun z _ => per z)
end
end VFTEmulators.Inter
