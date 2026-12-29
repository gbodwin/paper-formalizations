import SubsetFT.Undirected
namespace SubsetFT.Rect
open Std Scale
variable {n L a b : Nat} {s t x : Fin n} {f : Fault n} {G H : Rel n}
abbrev unit (n : Nat) : Cost n Nat := fun _ _ => 1

theorem positive (G : Rel n) : Positive G (unit n) :=
  fun _ _ _ => Nat.not_succ_le_zero _

theorem cost_hops {a} (p : Walk G (refineCost (unit n)) s t a) : a.cost = a.hops := by
  induction p with
  | nil => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem raiseBest (p : Best G (unit n) s t a) :
    Best G (refineCost (unit n)) s t ⟨a,a⟩ := by
  obtain ⟨⟨c,d⟩,q,rfl⟩ := p.1.lift
  have eq : c = d := cost_hops q
  subst d
  refine ⟨q,fun _ r => ⟨p.2 r.drop,fun _ => ?_⟩⟩
  rw [← cost_hops r]
  exact p.2 r.drop

/-- A long optimum factors into two short ends and a possibly empty middle.
Landmarks are chosen for all ordered pairs, so the argument can be iterated. -/
theorem factor {R : Hit.V n} (hit : Splits G (unit n) L R)
    (best : Best (cut G f) (unit n) s t a) (long : L < a) :
    ∃ x y i j k, x ∈ R ∧ y ∈ R ∧ i ≤ L ∧ k ≤ L ∧
      Walk (cut G f) (unit n) s x i ∧ Walk (cut G f) (unit n) x y j ∧
      Walk (cut G f) (unit n) y t k ∧ a = i+j+k := by
  induction a using Nat.strongRecOn generalizing s t with
  | ind a ih =>
    obtain ⟨z,hz,_,_,u,v,p,q,e,hu,hv⟩ := hit (raiseBest best) long
    have len : a = u.cost + v.cost := congrArg Refined.cost e
    have lt : u.cost < a := (cost_hops p).symm ▸ hu
    have rt : v.cost < a := (cost_hops q).symm ▸ hv
    rw [len] at best
    have left : ∃ x i j, x ∈ R ∧ i ≤ L ∧ Walk (cut G f) (unit n) s x i ∧
        Walk (cut G f) (unit n) x z j ∧ u.cost = i+j := by
      by_cases h : u.cost ≤ L
      · exact ⟨z,_,0,hz,h,p.drop,.nil,rfl⟩
      obtain ⟨x,y,i,j,k,hx,_,l,_,r,d,w,eq⟩ :=
        ih _ lt (best.left p.drop q.drop) (Nat.lt_of_not_ge h)
      exact ⟨x,i,_,hx,l,r,d.append w,by omega⟩
    obtain ⟨x,i,j,hx,l,r,d,eq⟩ := left
    by_cases h : v.cost ≤ L
    · exact ⟨x,z,i,j,_,hx,hz,l,h,r,d,q.drop,by omega⟩
    obtain ⟨w,y,m,o,k,_,hy,_,kL,p',q',r',eq'⟩ :=
      ih _ rt (best.right p.drop q.drop) (Nat.lt_of_not_ge h)
    exact ⟨x,y,i,_,k,hx,hy,l,kL,r,(d.append p').append q',r',by omega⟩

theorem save (p : Walk (cut G f) (unit n) s t a) :
    ∃ D : Edges n, D.length = a ∧ Walk (cut (keep G D) f) (unit n) s t a := by
  obtain ⟨_,q,rfl⟩ := p.lift
  obtain ⟨D,len,k⟩ := support q
  exact ⟨D,len.trans (cost_hops q).symm,k.drop.mono (fun _ _ e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩)⟩

theorem startList (sub : Sub H G) (p : Walk H (unit n) s t a)
    (best : Best G (unit n) s t a) (L : Nat) :
    ∃ V : Hit.V n, V.length ≤ L+1 ∧ V.length ≤ a+1 ∧ s ∈ V ∧
      ∀ x, x ∉ V → Within G (unit n) s x L → Walk (cut H (.vertex x)) (unit n) s t a := by
  induction p with
  | nil => exact ⟨[s],by simp,by simp,by simp,fun _ _ _ => .nil⟩
  | @step u v d q e ih =>
    have before : Best G (unit n) s u d := ⟨q.mono sub,fun _ k =>
      Nat.le_of_succ_le_succ (best.2 (.step k (sub e)))⟩
    obtain ⟨V,len,l,mem,k⟩ := ih before
    change Best G _ _ _ (d+1) at best
    have extend : ∀ x, x ∉ V → Within G (unit n) s x L → v ≠ x →
        Walk (cut H (.vertex x)) (unit n) s v (d+1) := by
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
    by_cases h : d+1 ≤ L
    · refine ⟨v::V,by simp; omega,by simp [unit]; omega,List.mem_cons_of_mem _ mem,?_⟩
      intro x hx near
      exact extend x (fun j => hx (List.mem_cons_of_mem _ j)) near
        (fun eq => hx (List.mem_cons.mpr (.inl eq.symm)))
    · refine ⟨V,len,by simp [unit]; omega,mem,?_⟩
      rintro x hx near
      apply extend _ hx near
      rintro rfl
      obtain ⟨_,r,le⟩ := near
      exact h (Nat.le_trans (best.2 r) le)

theorem ends (sub : Sub H G) (p : Walk H (unit n) s t a)
    (best : Best G (unit n) s t a) (L : Nat) :
    ∃ V : Hit.V n, V.length ≤ 2*(L+1) ∧ ∀ x, x ∉ V →
      Walk (cut H (.vertex x)) (unit n) s t a ∨
        (¬Within G (unit n) s x L ∧ ¬Within G (unit n) x t L) := by
  obtain ⟨U,lu,_,_,u⟩ := startList sub p best L
  obtain ⟨V,lv,_,_,v⟩ := startList (G := rev G) (H := rev H) (fun _ _ e => sub e) p.flip best.flip L
  refine ⟨U ++ V,by rw [List.length_append]; omega,?_⟩
  intro x hx
  by_cases h : Walk (cut H (.vertex x)) (unit n) s t a
  · exact .inl h
  refine .inr ⟨fun k => h (u x (fun j => hx (List.mem_append_left _ j)) k),?_⟩
  rintro ⟨_,q,le⟩
  have r := v x (fun j => hx (List.mem_append_right _ j)) ⟨_,q.flip,le⟩
  exact h (r.flip.mono (fun _ _ e => ⟨e.1,e.2.2,e.2.1⟩))

def Hubs (G : Rel n) (R : Hit.V n) (B : Edges n) :=
  (∀ r, r ∈ R → Base G (unit n) r B) ∧
  ∀ r z, r ∈ R → z ∈ R → ∀ f, single true true f → Supports G (unit n) r z f B

theorem healthy {R : Hit.V n} {B : Edges n}
    (hub : Hubs G R B) (h : s ∈ R ∨ t ∈ R)
    (p : Walk (cut G (.vertex x)) (unit n) s t a) (short : a ≤ L)
    (far : ¬Within G (unit n) s x L ∨ ¬Within G (unit n) x t L) :
    Within (cut (keep G B) (.vertex x)) (unit n) s t a := by
  have pg := p.mono (cutSub _ _)
  obtain ⟨b,hb⟩ := shortest (positive G) pg
  have route : Walk (keep G B) (unit n) s t b := by
    rcases h with hs|ht
    · obtain ⟨T,out,cov⟩ := (hub.1 s hs).1
      exact (out.2 hb).mono (fun _ _ e => ⟨out.1 e,cov _ _ e⟩)
    · obtain ⟨T,back,cov⟩ := (hub.1 t ht).2
      exact (back.2 hb).mono (fun _ _ e => ⟨back.1 e,cov _ _ e⟩)
  refine ⟨b,?_,hb.2 pg⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨c,d,l,r,eq⟩ := split_walk (x := x) route
    (fun i j e k => vertexMark x i j (fun z => k ⟨e,z⟩)) bad
  have := hb.2 pg
  rcases far with f|f
  · exact f ⟨_,l.mono (fun _ _ e => e.1),by omega⟩
  · exact f ⟨_,r.mono (fun _ _ e => e.1),by omega⟩

theorem farRoute {R : Hit.V n} {B : Edges n}
    (hub : Hubs G R B) (hit : Splits G (unit n) L R)
    (best : Best (cut G (.vertex x)) (unit n) s t a)
    (far : ¬Within G (unit n) s x L ∧ ¬Within G (unit n) x t L)
    (blocked : ∃ b, b ≤ a ∧ Walk G (unit n) s x b) :
    Within (cut (keep G B) (.vertex x)) (unit n) s t a := by
  have long : L < a := by
    obtain ⟨b,le,q⟩ := blocked
    apply Nat.lt_of_not_ge
    exact fun h => far.1 ⟨_,q,Nat.le_trans le h⟩
  obtain ⟨r,z,i,j,k,hr,hz,hi,hk,p,q,v,e⟩ := factor hit best long
  obtain ⟨_,l,lb⟩ := healthy hub (.inr hr) p hi (.inl far.1)
  obtain ⟨_,m,mb⟩ := hub.2 r z hr hz (.vertex x) rfl j ⟨_,q,Nat.le_refl _⟩
  obtain ⟨_,u,ub⟩ := healthy hub (.inl hz) v hk (.inr far.2)
  exact ⟨_,(l.append m).append u,by omega⟩

theorem expand {B D : Edges n} (sub : B ⊆ D) :
    Sub (cut (keep G B) f) (cut (keep G D) f) :=
  fun _ _ e => ⟨⟨e.1.1,sub e.1.2⟩,e.2⟩

theorem storeEnds {R : Hit.V n} {B : Edges n}
    (hub : Hubs G R B) (hit : Splits G (unit n) L R) (s t : Fin n)
    (f : Fault n) (hf : single true true f) :
    ∃ D : Edges n, D.length ≤ 2*L ∧ Supports G (unit n) s t f (D ++ B) := by
  by_cases ex : ∃ d, Walk (cut G f) (unit n) s t d
  · obtain ⟨_,r⟩ := ex
    obtain ⟨c,h⟩ := shortest (positive _) r
    suffices ∃ D : Edges n, D.length ≤ 2*L ∧
        Within (cut (keep G (D ++ B)) f) (unit n) s t c from by
      obtain ⟨D,len,_,q,le⟩ := this
      refine ⟨D,len,?_⟩
      rintro b ⟨_,p,k⟩
      exact ⟨_,q,Nat.le_trans le (Nat.le_trans (h.2 p) k)⟩
    by_cases short : c ≤ L
    · obtain ⟨D,len,q⟩ := save h.1
      exact ⟨D,by omega,_,q.mono (expand (fun _ e => List.mem_append_left _ e)),Nat.le_refl _⟩
    obtain ⟨u,v,i,j,k,hu,hv,hi,hk,p,q,z,eq⟩ := factor hit h (Nat.lt_of_not_ge short)
    obtain ⟨I,li,l⟩ := save p
    obtain ⟨K,lk,r⟩ := save z
    obtain ⟨_,m,le⟩ := hub.2 u v hu hv f hf j ⟨_,q,Nat.le_refl _⟩
    let D := (I ++ K) ++ B
    have a : I ⊆ D := fun _ e => List.mem_append_left _ (List.mem_append_left _ e)
    have b : K ⊆ D := fun _ e => List.mem_append_left _ (List.mem_append_right _ e)
    have d : B ⊆ D := fun _ e => List.mem_append_right _ e
    exact ⟨I ++ K,by rw [List.length_append]; omega,_,
      ((l.mono (expand a)).append (m.mono (expand d))).append (r.mono (expand b)),by omega⟩
  · refine ⟨[],Nat.zero_le _,?_⟩
    rintro _ ⟨c,q,_⟩
    exact False.elim (ex ⟨c,q⟩)
end SubsetFT.Rect
