import SubsetFT.SampledUnion
namespace SubsetFT.Draw
open Review Std Scale Select Path Rect
variable {n L : Nat} {s t x u v y : Fin n} {G H : Rel n} {l m : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {a b c : A}

omit [Scale A] [LE A] in
theorem cutPrefix (p : route G w u s l a) (q : route H w v s (l++m) b) :
    ∃ c, route H w v u m c := by
  induction l generalizing s a b with
  | nil => obtain ⟨rfl,_⟩ := p;exact ⟨_,q⟩
  | cons i l ih =>
    rw [List.cons_append,route] at q
    obtain ⟨_,_,g,_⟩ := p
    obtain ⟨_,_,r,_⟩ := q
    exact ih g r

theorem trace (un : Unique G w) {J : Rel n} (sub : Sub J G) (small : Sub H J)
    (r : route J w v u l a) (opt : Best J w u v a) (q : Within H w u v a) :
    ∃ d, route H w v u l d := by
  obtain ⟨_,g,_⟩ := force un sub small (show Pick J w u v l from ⟨a,r,opt⟩) (by
    rintro b ⟨_,k,h⟩
    obtain ⟨_,p,z⟩ := q
    exact ⟨_,p,le_trans z (le_trans (opt.2 k) h)⟩)
  exact ⟨_,g⟩

variable {F : Plan n A}
open Classical in
noncomputable def eligible (F : Plan n A) (y t : Fin n) :=
  (F.area y).filter (fun i => decide (¬F.anc i t))

theorem domain : v ∈ eligible F y t ↔ F.anc y v ∧ ¬F.anc v t := by
  simp [eligible,Plan.area,Plan.anc,member_branch]

theorem restrict (F : Plan n A) (y t : Fin n) :
    Sharp.inside (F.J t) (F.area y) = Sharp.inside (F.J t) (eligible F y t) := by
  funext i j
  apply propext
  simp only [Sharp.inside,domain,Plan.area,member_branch]
  exact ⟨fun h => ⟨h.1,⟨h.2.1,h.1.2.1⟩,h.2.2,h.1.2.2⟩,fun h => ⟨h.1,h.2.1.1,h.2.2.1⟩⟩

def Held (F : Plan n A) (x u : Fin n) (l : Hit.V n) (D : Edges n) :=
  ContainsOn (F.store x D) u l

/-- A long partial detour is included with its actual arc orientations.
Every arc already in the root tree is paid for by F.H. -/
theorem charge (F : Plan n A) (un : Unique F.G F.w) (y t : Fin n) (h : 0 < L) :
    let N := (F.area y).length
    let U := eligible F y t
    ∃ (R D : Edges n) (B : Fin n → Edges n),
      R.length ≤ N ∧ D.length*L ≤ 4*U.length*U.length ∧
      (∀ z, (B z).length ≤ 2*U.length ∧ Base (Sharp.inside (F.J t) U) F.w z (B z)) ∧
      ∀ x u v a b c l, F.anc y x → F.anc x t →
      Walk (F.C x) F.w F.s u a → route (F.J t) F.w v u l b →
      Walk (F.C x) F.w v t c → Best (F.C x) F.w F.s t (a+b+c) →
      L ≤ (u::l).length →
      Held F x u l (D ++ R) ∧ Happens U L (fun W => Held F x u l (W.flatMap B ++ R)) := by
  intro N U
  obtain ⟨R,billR,reenter⟩ := F.reentry y t
  have sub : Sub (F.J t) F.G := fun _ _ e => e.1
  have uniq : Unique (F.J t) F.w := fun _ sm => un (fun _ _ e => sub (sm e))
  obtain ⟨D,B,_,sz,mem,trees,hit⟩ := selected (fun _ _ e => F.pos (sub e)) uniq U h
  refine ⟨R,D,B,billR,sz,trees,?_⟩
  intro x u v a b c l yx xt left m right opt long
  have middle := list_to_walk m
  have avoid := Plan.avoids xt
  have before := opt.left (left.append (middle.mono avoid)) right
  have best : Best (F.J t) F.w u v b := ⟨middle,fun _ w =>
    (before.right left (middle.mono avoid)).2 (w.mono avoid)⟩
  rcases Plan.dichotomy y (left.mono (cutSub _ _)) middle with ins|ext
  · rw [restrict] at ins
    have inc : Sub (Sharp.inside (F.J t) U) (F.J t) := fun _ _ e => e.1
    obtain ⟨k,p⟩ := walk_to_list ins
    have same := uniq (fun _ _ e => e) best m (changeGraph inc p)
    subst k
    have pick : Pick (Sharp.inside (F.J t) U) F.w u v l :=
      ⟨_,p,ins,fun _ q => best.2 (q.mono inc)⟩
    have use : ∀ E : Edges n, (∀ i j, Arc u l i j → (i,j) ∈ E) → Held F x u l (E ++ R) := by
      intro E cov i j edge
      have e := avoid (arcIn m edge)
      exact ⟨⟨e.1,List.mem_append_left _ (List.mem_append_left _ (cov i j edge))⟩,e.2⟩
    exact ⟨use D (fun i j e => (mem i j).mpr ⟨u,v,l,pick,long,e⟩),
      change (hit u v l pick long) (fun W q => use _ (fun i j e => (q i j e).2))⟩
  obtain ⟨_,q,le⟩ := ext
  obtain ⟨_,r,z⟩ := reenter x yx xt _ _ q
  obtain ⟨k,g⟩ := walk_to_list left
  obtain ⟨_,p⟩ := trace un (cutSub _ _) (Plan.forget (F:=F) (Z:=R))
    (Select.join g (changeGraph avoid m)) before ⟨_,r,le_trans z le⟩
  obtain ⟨_,a⟩ := cutPrefix g p
  have free : ∀ E : Edges n, Held F x u l (E ++ R) :=
    fun _ _ _ e => Plan.growStore (fun _ he => List.mem_append_right _ he) (arcIn a e)
  exact ⟨free _,certain h U (fun _ => free _)⟩
end SubsetFT.Draw
