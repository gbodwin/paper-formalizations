import OriginSelect
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

theorem lost (v : V) (cap : ∀ z∈s, mass s Prod.fst z.1 ≤ h) :
    count s (fun z => inc s z.1 v) ≤ mass s Prod.snd v * h := by
  let l := (select s (fun z => z.2=v)).map Prod.fst
  have e : l.length=mass s Prod.snd v := List.length_map _
  rw [←e]
  apply capacity _ Prod.fst
  · intro z m
    exact List.mem_map.mpr ⟨(z.1,v),sel.mpr ⟨(sel.mp m).2,rfl⟩,rfl⟩
  intro q m
  obtain ⟨z,i,rfl⟩ := List.mem_map.mp m
  exact Nat.le_trans (mono sub) (cap z (sel.mp i).1)

theorem First.cut (u : First E s xs) (K : P × V → Prop) (ys : List V) (sub' : ys ⊆ xs)
    (keep : ∀ z∈s, K z → ∀ x∈s, x.1=z.1 → x.2∈xs → K x ∧ x.2∈ys) :
    First E (select s K) ys := by
  intro z m
  obtain ⟨n,a⟩ := sel.mp m
  obtain ⟨x,i,b,c,e⟩ := u z n
  obtain ⟨j,f⟩ := keep z n a x i c.1 b
  exact ⟨x,sel.mpr ⟨i,j⟩,f,c,fun w r g l => e w (sel.mp r).1 g (sub' l)⟩

theorem prune (s : Rows P V) (ps : List P) (vs xs : List V) (a b h : Nat)
    (u : First E s xs) (sx : xs ⊆ vs) (nd : xs.Nodup)
    (r : ∀ z∈s, z.1∈ps) (c : ∀ z∈s, z.2∈vs)
    (cap : ∀ z∈s, mass s Prod.fst z.1 ≤ h) :
    ∃ t l w y, List.Sublist t s ∧ List.Sublist l ps ∧ List.Sublist w vs ∧ List.Sublist y xs ∧
      s.length ≤ t.length + ps.length*a + vs.length*b + xs.length*(b*h) ∧
      First E t y ∧ y ⊆ w ∧
      (∀ z∈t, z.1∈l) ∧ (∀ z∈t, z.2∈w) ∧
      (∀ q∈l, a < mass t Prod.fst q) ∧ (∀ v∈w, b < mass t Prod.snd v) := by
  classical
  by_cases row : ∃ q∈ps, mass s Prod.fst q ≤ a
  · obtain ⟨q,i,j⟩ := row
    let t := select s (fun z => z.1≠q)
    have e : mass s Prod.fst q + t.length = s.length := part s (fun z => z.1=q)
    have l : (ps.erase q).length + 1 = ps.length := by
      rw [List.length_erase_of_mem i];have := List.length_pos_of_mem i;omega
    have g : First E t xs := u.cut _ _ (fun _ m => m)
      (fun _ _ k _ _ m z => ⟨m.symm ▸ k,z⟩)
    obtain ⟨t',p',v',x',tt,pp,vv,xx,bill,z⟩ :=
      prune t (ps.erase q) vs xs a b h g sx nd
        (fun z m => (List.mem_erase_of_ne (sel.mp m).2).mpr (r z (sel.mp m).1))
        (fun z m => c z (sel.mp m).1)
        (fun z m => Nat.le_trans (mono sub) (cap z (sel.mp m).1))
    refine ⟨t',p',v',x',tt.trans sub,pp.trans List.erase_sublist,vv,xx,?_,z⟩
    rw [←l,Nat.succ_mul];omega
  by_cases col : ∃ v∈vs, mass s Prod.snd v ≤ b
  · obtain ⟨v,i,j⟩ := col
    have l : (vs.erase v).length + 1 = vs.length := by
      rw [List.length_erase_of_mem i];have := List.length_pos_of_mem i;omega
    by_cases mark : v∈xs
    · let t := select s (fun z => ¬inc s z.1 v)
      have e : count s (fun z => inc s z.1 v) + t.length = s.length := part s _
      have price := Nat.le_trans (lost v cap) (Nat.mul_le_mul_right h j)
      have f : (xs.erase v).length + 1 = xs.length := by
        rw [List.length_erase_of_mem mark];have := List.length_pos_of_mem mark;omega
      have g : First E t (xs.erase v) := by
        apply u.cut _ _ List.erase_subset
        intro z _ k x m eq n
        have ne : x.2≠v := by
          intro same
          apply k
          rw [←eq,←same]; exact m
        exact ⟨by rw [eq]; exact k,(List.mem_erase_of_ne ne).mpr n⟩
      have ss : xs.erase v ⊆ vs.erase v := by
        intro x m
        by_cases xv : x=v
        · subst x
          exact False.elim ((List.Nodup.not_mem_erase nd) m)
        exact (List.mem_erase_of_ne xv).mpr (sx (List.erase_subset m))
      have cc : ∀ z∈t,z.2∈vs.erase v := by
        intro z m
        have ne : z.2≠v := by
          intro eq; apply (sel.mp m).2; rw [←eq]; exact (sel.mp m).1
        exact (List.mem_erase_of_ne ne).mpr (c z (sel.mp m).1)
      obtain ⟨t',p',v',x',tt,pp,vv,xx,bill,z⟩ :=
        prune t ps (vs.erase v) (xs.erase v) a b h g ss (nd.erase v)
          (fun z m => r z (sel.mp m).1) cc
          (fun z m => Nat.le_trans (mono sub) (cap z (sel.mp m).1))
      refine ⟨t',p',v',x',tt.trans sub,pp,vv.trans List.erase_sublist,
        xx.trans List.erase_sublist,?_,z⟩
      rw [←l,←f,Nat.succ_mul,Nat.succ_mul];omega
    let t := select s (fun z => z.2≠v)
    have e : mass s Prod.snd v + t.length = s.length := part s (fun z => z.2=v)
    have ne : ∀ x∈xs,x≠v := by intro x m eq; exact mark (eq ▸ m)
    have g : First E t xs := u.cut _ _ (fun _ m => m)
      (fun _ _ _ _ _ _ z => ⟨ne _ z,z⟩)
    have ss : xs ⊆ vs.erase v :=
      fun {x} m => (List.mem_erase_of_ne (ne x m)).mpr (sx m)
    obtain ⟨t',p',v',x',tt,pp,vv,xx,bill,z⟩ :=
      prune t ps (vs.erase v) xs a b h g ss nd (fun z m => r z (sel.mp m).1)
        (fun z m => (List.mem_erase_of_ne (sel.mp m).2).mpr (c z (sel.mp m).1))
        (fun z m => Nat.le_trans (mono sub) (cap z (sel.mp m).1))
    refine ⟨t',p',v',x',tt.trans sub,pp,vv.trans List.erase_sublist,xx,?_,z⟩
    rw [←l,Nat.succ_mul];omega
  exact ⟨s,ps,vs,xs,List.Sublist.refl _,List.Sublist.refl _,List.Sublist.refl _,
    List.Sublist.refl _,by omega,u,sx,r,c,
    fun q m => Nat.lt_of_not_ge (fun e => row ⟨q,m,e⟩),
    fun v m => Nat.lt_of_not_ge (fun e => col ⟨v,m,e⟩)⟩
termination_by ps.length+vs.length
decreasing_by all_goals omega

end Bridge.Clean.Origin
