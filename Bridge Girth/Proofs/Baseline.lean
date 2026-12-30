import Protected
set_option autoImplicit false
namespace Bridge.Clean
variable {n p a b A : Nat}

/-- Demanding individual edges of an oriented complete bipartite graph also
works at arbitrarily high stretch. The n² ceiling allows diagonal demands. -/
theorem Preserver.baseline (cap : Preserver n p a b A) (hn : 2 ≤ n)
    (hp : p ≤ n*n) : p ≤ 9*A := by
  let r := n/2
  let l := List.range r
  let vs := l.map (Prod.mk false) ++ l.map (Prod.mk true)
  let G := fun (x y : Bool × Nat) => x.1 = false ∧ y.1 = true ∧ x.2 < r ∧ y.2 < r
  let src := (square l).take p
  let enc := fun z : Nat × Nat => ((false,z.1),(true,z.2))
  let D := src.map enc
  have nd : vs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨mapDistinct List.nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).2),
      mapDistinct List.nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).2),?_⟩
    intro x hx y hy e; subst y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,h⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (Prod.mk.inj h).1
  have graph : ∀ x y, G x y → x ∈ vs ∧ y ∈ vs ∧ x ≠ y := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨rfl,rfl,hx,hy⟩
    simp [vs,l,hx,hy]
  have arcs : ∀ d ∈ D, G d.1 d.2 := by
    intro d hd
    obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hx,hy⟩ := inSquare.mp (List.take_subset p (square l) h)
    exact ⟨rfl,rfl,List.mem_range.mp hx,List.mem_range.mp hy⟩
  have len : D.length = min p (r*r) := by simp [D,src,sqLength,l]
  have size : vs.length ≤ n := by simp only [vs,l,List.length_append,List.length_map,List.length_range]; unfold r; omega
  obtain ⟨H,ha,subgraph,routes⟩ := cap _ vs G D nd size graph (by omega)
    (fun d hd => ⟨(graph _ _ (arcs d hd)).1,(graph _ _ (arcs d hd)).2.1⟩)
  have dn : D.Nodup := by
    apply mapDistinct ((List.take_sublist p _).nodup (sqND List.nodup_range))
    rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
    simpa [enc] using h
  have few : D.length ≤ H.length := by
    apply dn.length_le_of_subset
    rintro ⟨x,y⟩ h
    have e : G x y := arcs _ h
    obtain ⟨m,_,v,f,g,walk⟩ := routes _ h 1 (Route.single e)
    change v 0 = x at f
    change v m = y at g
    have ht : 0 < m := by
      by_cases hm : m = 0
      · subst m; exact False.elim ((graph _ _ e).2.2 (f.symm.trans g))
      omega
    have one : m = 1 := by
      by_cases big : 1 < m
      · have first : (v 1).1 = true := (subgraph _ _ (walk 0 ht)).2.1
        have second : (v 1).1 = false := (subgraph _ _ (walk 1 big)).1
        simp [first] at second
      omega
    subst m
    rw [← f,← g]
    exact walk 0 ht
  have le : n ≤ 3*r := by unfold r; omega
  have sq := Nat.mul_le_mul le le
  rw [Nat.mul_mul_mul_comm 3 r] at sq
  omega

/-- Work at a 1/C fraction of the cutoff. -/
def span (T p C : Nat) := (T-1)/(2*p*C)

theorem scales {T C k g : Nat} (hp : 0 < p) (hc : 0 < C) (hg : 0 < g)
    (large : 2*p*C < T) (cmp : k ≤ C*g) :
    0 < span T p C ∧ 2*p*k*span T p C < T*g ∧ T ≤ 4*C*(p*span T p C) := by
  have mul := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hp) hc
  let L := span T p C
  have posL : 0 < L := (Nat.le_div_iff_mul_le mul).mpr (by omega)
  have lt : 2*p*C*L < T := Nat.lt_of_le_of_lt (Nat.mul_div_le (T-1) (2*p*C)) (by omega)
  refine ⟨posL,?_,?_⟩
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*p) cmp))
    rw [← Nat.mul_assoc (2*p),Nat.mul_right_comm _ g]
    exact Nat.mul_lt_mul_of_pos_right lt hg
  have lower : T-1 < 2*p*C*(L+1) := Nat.lt_mul_div_succ _ mul
  rw [Nat.mul_add,Nat.mul_one] at lower
  have h := Nat.le_mul_of_pos_right (2*p*C) posL
  have eq : 4*C*(p*L) = 2*(2*p*C*L) := by
    rw [show 4=2*2 by rfl]; ac_rfl
  change T ≤ 4*C*(p*L)
  rw [eq]; omega

end Bridge.Clean
