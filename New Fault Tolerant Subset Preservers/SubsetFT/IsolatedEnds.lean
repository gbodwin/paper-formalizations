import SubsetFT.Random33
namespace SubsetFT.Uniform
open Std Scale Select Review Rect
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n L : Nat} {s t x : Fin n} {G H : Rel n} {w : Cost n A}
variable {f : Fault n} {a : Refined A} {R : Hit.V n} {B : Edges n}

omit [LE A] [Scale A] in
theorem hops (p : Walk G (refineCost w) s t a) : Walk G (unit n) s t a.hops := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact .step ih e

omit [LE A] [Scale A] in
theorem strip {l : Hit.V n} (q : route G (refineCost w) t s l a) :
    route G w t s l a.cost ∧ l.length = a.hops := by
  induction l generalizing s a with
  | nil => obtain ⟨rfl,rfl⟩ := q; exact ⟨⟨rfl,rfl⟩,rfl⟩
  | cons u l ih =>
    obtain ⟨e,b,r,rfl⟩ := q
    obtain ⟨p,len⟩ := ih r
    exact ⟨⟨e,_,p,rfl⟩,by change _ = 1+b.hops;rw [List.length_cons,len,Nat.add_comm]⟩

theorem fewHops (proj : projects G (unit n) w) (sub : Sub H G)
    (p : Best H (refineCost w) s t a) : Best H (unit n) s t a.hops := by
  have base : Best H w s t a.cost := by
    refine ⟨p.1.drop,?_⟩
    intro b r
    obtain ⟨_,q,rfl⟩ := r.lift
    exact (p.2 q).1
  obtain ⟨l,q⟩ := walk_to_list p.1
  obtain ⟨r,len⟩ := strip q
  obtain ⟨c,k,opt⟩ := proj sub r base
  rw [← len,← Draw.cost k]
  exact opt

theorem factor (hit : Splits G w L R) (best : Best (cut G f) (refineCost w) s t a)
    (long : L < a.hops) :
    ∃ x y i j k, x ∈ R ∧ y ∈ R ∧ i.hops ≤ L ∧ k.hops ≤ L ∧
      Walk (cut G f) (refineCost w) s x i ∧ Walk (cut G f) (refineCost w) x y j ∧
      Walk (cut G f) (refineCost w) y t k ∧ a = i+j+k := by
  generalize eq : a.hops = m
  induction m using Nat.strongRecOn generalizing s t a with
  | ind m ih =>
    obtain ⟨z,hz,_,_,u,v,p,q,rfl,hu,hv⟩ := hit best long
    subst m
    have left : ∃ x i j, x ∈ R ∧ i.hops ≤ L ∧ Walk (cut G f) (refineCost w) s x i ∧
        Walk (cut G f) (refineCost w) x z j ∧ u = i+j := by
      by_cases h : u.hops ≤ L
      · exact ⟨z,_,0,hz,h,p,.nil,(add_zero _).symm⟩
      obtain ⟨x,y,i,j,k,hx,_,l,_,r,d,b,g⟩ :=
        ih _ hu (best.left p q) (Nat.lt_of_not_ge h) rfl
      exact ⟨x,i,_,hx,l,r,d.append b,g.trans (assoc _ _ _)⟩
    obtain ⟨x,i,j,hx,l,r,d,e⟩ := left
    by_cases h : v.hops ≤ L
    · exact ⟨x,z,i,j,_,hx,hz,l,h,r,d,q,by rw [e]⟩
    obtain ⟨b,y,i',j',k,_,hy,_,kL,p',q',r',e'⟩ :=
      ih _ hv (best.right p q) (Nat.lt_of_not_ge h) rfl
    exact ⟨x,y,i,_,k,hx,hy,l,kL,r,(d.append p').append q',r',by rw [e,e'];simp only [assoc]⟩

omit [LE A] [Scale A] in
theorem save (p : Walk (cut G f) (refineCost w) s t a) :
    ∃ D : Edges n, D.length = a.hops ∧ Walk (cut (keep G D) f) (refineCost w) s t a := by
  obtain ⟨D,len,q⟩ := support p
  exact ⟨D,len,q.mono (fun _ _ e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩)⟩
omit [LE A] [Scale A] in
theorem startList (sub : Sub H G) (p : Walk H (refineCost w) s t a)
    (best : Best G (unit n) s t a.hops) (L : Nat) :
    ∃ V : Hit.V n, V.length ≤ L+1 ∧ V.length ≤ a.hops+1 ∧ s ∈ V ∧
      ∀ x, x ∉ V → Within G (unit n) s x L → Walk (cut H (.vertex x)) (refineCost w) s t a := by
  induction p with
  | nil => exact ⟨[s],by simp,by simp,by simp,fun _ _ _ => .nil⟩
  | @step u v d q e ih =>
    have before : Best G (unit n) s u d.hops := ⟨(hops q).mono sub,fun _ k =>
      Nat.le_of_succ_le_succ (best.2 (.step k (sub e)))⟩
    obtain ⟨V,len,l,mem,k⟩ := ih before
    change Best G (unit n) s v (d.hops+1) at best
    have extend : ∀ x, x ∉ V → Within G (unit n) s x L → v ≠ x →
        Walk (cut H (.vertex x)) (refineCost w) s v (d+refineCost w u v) := by
      intro x hx near ne
      have z := k x hx near
      have ux : u ≠ x := by
        intro eq
        cases z with
        | nil =>
          -- A zero-length prefix must also exclude its initial vertex.
          exact hx (eq ▸ mem)
        | step _ edge => exact edge.2.2 eq
      exact .step z ⟨e,ux,ne⟩
    by_cases h : d.hops+1 ≤ L
    · refine ⟨v::V,by simp; omega,by change _ ≤ d.hops+1+1; simp; omega,List.mem_cons_of_mem _ mem,?_⟩
      intro x hx near
      exact extend x (fun j => hx (List.mem_cons_of_mem _ j)) near
        (fun eq => hx (List.mem_cons.mpr (.inl eq.symm)))
    · refine ⟨V,len,by change _ ≤ d.hops+1+1; omega,mem,?_⟩
      rintro x hx near
      apply extend _ hx near
      rintro rfl
      obtain ⟨_,r,le⟩ := near
      exact h (Nat.le_trans (best.2 r) le)

theorem ends (sub : Sub H G) (p : Walk H (refineCost w) s t a)
    (best : Best G (unit n) s t a.hops) (L : Nat) :
    ∃ V : Hit.V n, V.length ≤ 2*(L+1) ∧ ∀ x, x ∉ V →
      Walk (cut H (.vertex x)) (refineCost w) s t a ∨
        (¬Within G (unit n) s x L ∧ ¬Within G (unit n) x t L) := by
  obtain ⟨U,lu,_,_,u⟩ := startList sub p best L
  obtain ⟨V,lv,_,_,v⟩ := startList (w:=rev w) (G := rev G) (H := rev H) (fun _ _ e => sub e) p.flip best.flip L
  refine ⟨U ++ V,by rw [List.length_append]; omega,?_⟩
  intro x hx
  by_cases h : Walk (cut H (.vertex x)) (refineCost w) s t a
  · exact .inl h
  refine .inr ⟨fun k => h (u x (fun j => hx (List.mem_append_left _ j)) k),?_⟩
  rintro ⟨_,q,le⟩
  have r := v x (fun j => hx (List.mem_append_right _ j)) ⟨_,q.flip,le⟩
  exact h (r.flip.mono (fun _ _ e => ⟨e.1,e.2.2,e.2.1⟩))

end SubsetFT.Uniform
