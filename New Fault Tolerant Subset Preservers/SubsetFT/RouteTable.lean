import SubsetFT.SampleRate
namespace SubsetFT.Uniform
open Std Scale Select Review Rect
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n : Nat} {G H : Rel n} {w : Cost n A} {S T : Hit.V n} {dir : Bool}

def Lists (G : Rel n) (w : Cost n A) (P : Hit.Family n) :=
  ∀ s t f l, Pick (cut G f) w s t l → s::l ∈ P

theorem table (pos : Positive G w) (un : Unique G w) :
    ∃ P : Hit.Family n, (∀ p, p ∈ P → p.Nodup) ∧ P.length ≤ queryCount n ∧ Lists G w P := by
  classical
  let J := cross (cross (List.finRange n) (List.finRange n)) (faults n)
  let I := (Fin n × Fin n) × Fault n
  have choose : ∀ i : I, ∃ p : Hit.V n, p.Nodup ∧
      ∀ l, Pick (cut G i.2) w i.1.1 i.1.2 l → i.1.1::l = p := by
    intro i
    by_cases h : ∃ l, Pick (cut G i.2) w i.1.1 i.1.2 l
    · obtain ⟨l,k⟩ := h
      exact ⟨_,nodup (fun _ _ e => pos e.1) k,fun m v =>
        congrArg (List.cons _) (only un (cutSub _ _) v k)⟩
    exact ⟨[],by simp,fun l v => False.elim (h ⟨l,v⟩)⟩
  let F := fun i => Classical.choose (choose i)
  refine ⟨J.map F,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact (Classical.choose_spec (choose i)).1
  · have e : J.length = queryCount n := by simp [J,queryCount,faults,cross_len]
    rw [List.length_map,e];exact Nat.le_refl _
  intro s t f l p
  let i : I := ((s,t),f)
  have hi : i ∈ J := cross_mem.mpr ⟨cross_mem.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,allFaults f⟩
  exact List.mem_map.mpr ⟨i,hi,((Classical.choose_spec (choose i)).2 _ p).symm⟩

def Used (G : Rel n) (w : Cost n A) (S T : Hit.V n) (i j : Fin n) :=
  ∃ s t f l, s ∈ S ∧ t ∈ T ∧ single true true f ∧ Pick (cut G f) w s t l ∧ Arc s l i j

def Chosen (dir : Bool) (G : Rel n) (w : Cost n A) (S T : Hit.V n) : Rel n :=
  fun i j => Used G w S T i j ∨ (dir = false ∧ Used G w S T j i)

theorem includeUnion (un : Unique G w) {D : Edges n}
    (pr : Preserves G (keep G D) (refineCost w) (productPairs S T) (single true true)) :
    Covers dir (Chosen dir G w S T) D := by
  have mem : ∀ {i j}, Used G w S T i j → (i,j) ∈ D := by
    rintro i j ⟨s,t,f,l,hs,ht,hf,p,e⟩
    have sub : Sub (cut (keep G D) f) (cut G f) := fun _ _ g => ⟨g.1.1,g.2⟩
    obtain ⟨_,q,_⟩ := force un (cutSub _ _) sub p
      (fun d => (pr.drop.2 _ hf _ _ ⟨hs,ht⟩ d).mp)
    exact (arcIn q e).1.2
  rintro i j (h|⟨b,h⟩)
  · exact .inl (mem h)
  exact .inr ⟨b,mem h⟩

theorem projected (pos : Positive G w) (mode : Regime dir G w) (proj : projects G (unit n) w)
    (S T : Hit.V n) :
    (dir = false → Symm (Chosen dir G w S T)) ∧
    Preserves G (Chosen dir G w S T) (unit n) (productPairs S T) (single true true) := by
  have sub : Sub (Used G w S T) G := by
    rintro i j ⟨_,_,_,_,_,_,_,⟨_,q,_⟩,e⟩
    exact (arcIn q e).1
  refine ⟨?_,preserves_of_route ?_ ?_⟩
  · rintro h i j (e|⟨_,e⟩)
    · exact .inr ⟨h,e⟩
    exact .inl e
  · rintro i j (e|⟨h,e⟩)
    · exact sub e
    exact (mode.2 h).2.1 (sub e)
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,r,le⟩
  have switch : ∀ {v c}, Walk (cut G f) (unit n) s v c → ∃ a, Walk (cut G f) w s v a := by
    intro v c p
    induction p with
    | nil => exact ⟨_,.nil⟩
    | step _ e ih => obtain ⟨_,q⟩ := ih; exact ⟨_,.step q e⟩
  obtain ⟨_,p⟩ := switch r
  obtain ⟨l,a,g,h⟩ := existsPick (fun _ _ e => pos e.1) p
  obtain ⟨_,j,opt⟩ := proj (cutSub _ _) g h
  refine ⟨_,list_to_walk (routeOn j ?_),Nat.le_trans (opt.2 r) le⟩
  exact fun _ _ e => ⟨.inl ⟨s,t,f,l,hs,ht,hf,⟨a,g,h⟩,e⟩,(arcIn g e).2⟩
end SubsetFT.Uniform
