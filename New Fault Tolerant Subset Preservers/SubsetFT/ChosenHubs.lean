import SubsetFT.IsolatedEnds
namespace SubsetFT.Uniform
open Std Scale Select Review Rect
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n L : Nat} {s t x : Fin n} {G : Rel n} {w : Cost n A}
variable {f : Fault n} {a : Refined A} {R : Hit.V n} {B : Edges n}

def Hubs (G : Rel n) (w : Cost n A) (R : Hit.V n) (B : Edges n) :=
  (∀ r, r ∈ R → Base G (refineCost w) r B) ∧
  ∀ r z, r ∈ R → z ∈ R → ∀ f, single true true f → Supports G (refineCost w) r z f B

omit [Add A] [Scale A] in
theorem positiveRef (pos : Positive G w) : Positive G (refineCost w) :=
  fun _ _ e h => pos e h.1

theorem plus {i j k m : A} (h : i ≤ j) (g : k ≤ m) : i+k ≤ j+m :=
  le_trans ((shift _ _ _).mpr h) (leftShift.mpr g)

theorem healthy (pos : Positive G w) (proj : projects G (unit n) w)
    (hub : Hubs G w R B) (h : s ∈ R ∨ t ∈ R)
    (p : Walk (cut G (.vertex x)) (refineCost w) s t a) (short : a.hops ≤ L)
    (far : ¬Within G (unit n) s x L ∨ ¬Within G (unit n) x t L) :
    Within (cut (keep G B) (.vertex x)) (refineCost w) s t a := by
  have pg := p.mono (cutSub _ _)
  obtain ⟨b,hb⟩ := shortest (positiveRef pos) pg
  have via : Walk (keep G B) (refineCost w) s t b := by
    rcases h with hs|ht
    · obtain ⟨T,out,cov⟩ := (hub.1 s hs).1
      exact (out.2 hb).mono (fun _ _ e => ⟨out.1 e,cov _ _ e⟩)
    · obtain ⟨T,back,cov⟩ := (hub.1 t ht).2
      exact (back.2 hb).mono (fun _ _ e => ⟨back.1 e,cov _ _ e⟩)
  refine ⟨b,?_,hb.2 pg⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨c,d,l,r,eq⟩ := split_walk (x := x) via
    (fun i j e k => vertexMark x i j (fun z => k ⟨e,z⟩)) bad
  have bound := (fewHops proj (fun _ _ e => e) hb).2 (hops pg)
  rw [eq] at bound
  change c.hops+d.hops ≤ a.hops at bound
  rcases far with g|g
  · exact g ⟨_,(hops l).mono (fun _ _ e => e.1),by omega⟩
  · exact g ⟨_,(hops r).mono (fun _ _ e => e.1),by omega⟩

theorem farRoute (pos : Positive G w) (proj : projects G (unit n) w)
    (hub : Hubs G w R B) (hit : Splits G w L R)
    (best : Best (cut G (.vertex x)) (refineCost w) s t a)
    (far : ¬Within G (unit n) s x L ∧ ¬Within G (unit n) x t L)
    (long : L < a.hops) :
    Within (cut (keep G B) (.vertex x)) (refineCost w) s t a := by
  obtain ⟨r,z,i,j,k,hr,hz,hi,hk,p,q,v,e⟩ := factor hit best long
  obtain ⟨_,l,lb⟩ := healthy pos proj hub (.inr hr) p hi (.inl far.1)
  obtain ⟨_,m,mb⟩ := hub.2 r z hr hz (.vertex x) rfl j ⟨_,q,le_refl _⟩
  obtain ⟨_,u,ub⟩ := healthy pos proj hub (.inl hz) v hk (.inr far.2)
  exact ⟨_,(l.append m).append u,by rw [e];exact plus (plus lb mb) ub⟩

theorem storeEnds (pos : Positive G w)
    (hub : Hubs G w R B) (hit : Splits G w L R) (s t : Fin n)
    (f : Fault n) (hf : single true true f) :
    ∃ D : Edges n, D.length ≤ 2*L ∧ Supports G (refineCost w) s t f (D ++ B) := by
  by_cases ex : ∃ d, Walk (cut G f) (refineCost w) s t d
  · obtain ⟨_,r⟩ := ex
    obtain ⟨c,h⟩ := shortest (fun _ _ e => positiveRef pos e.1) r
    suffices ∃ D : Edges n, D.length ≤ 2*L ∧
        Within (cut (keep G (D ++ B)) f) (refineCost w) s t c from by
      obtain ⟨D,len,_,q,le⟩ := this
      refine ⟨D,len,?_⟩
      rintro b ⟨_,p,k⟩
      exact ⟨_,q,le_trans le (le_trans (h.2 p) k)⟩
    by_cases short : c.hops ≤ L
    · obtain ⟨D,len,q⟩ := save h.1
      exact ⟨D,by omega,_,q.mono (expand (fun _ e => List.mem_append_left _ e)),le_refl _⟩
    obtain ⟨u,v,i,j,k,hu,hv,hi,hk,p,q,z,eq⟩ := factor hit h (Nat.lt_of_not_ge short)
    obtain ⟨I,li,l⟩ := save p
    obtain ⟨K,lk,r⟩ := save z
    obtain ⟨_,m,le⟩ := hub.2 u v hu hv f hf j ⟨_,q,le_refl _⟩
    let D := (I ++ K) ++ B
    have a : I ⊆ D := fun _ e => List.mem_append_left _ (List.mem_append_left _ e)
    have b : K ⊆ D := fun _ e => List.mem_append_left _ (List.mem_append_right _ e)
    have d : B ⊆ D := fun _ e => List.mem_append_right _ e
    exact ⟨I ++ K,by rw [List.length_append]; omega,_,
      ((l.mono (expand a)).append (m.mono (expand d))).append (r.mono (expand b)),by rw [eq];exact plus (plus (le_refl _) le) (le_refl _)⟩
  · refine ⟨[],Nat.zero_le _,?_⟩
    rintro _ ⟨c,q,_⟩
    exact False.elim (ex ⟨c,q⟩)
end SubsetFT.Uniform
