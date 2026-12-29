import SubsetFT.TerminalFaults
namespace SubsetFT.Suffix
open Select Review Rect Uniform
variable {n L : Nat} {s t i j : Fin n} {G : Rel n} {l S T : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

def Local (G : Rel n) (w : Cost n A) (s t : Fin n) (L : Nat) (i j : Fin n) :=
  ∃ x k l, Pick G w s t k ∧ x ∈ s::k ∧ Within G (unit n) x t L ∧
    Pick (cut G (.vertex x)) w s t l ∧ (i,j) ∈ tailEdges s l L

def H₂ (G : Rel n) (w : Cost n A) (S T : Hit.V n) (L : Nat) : Rel n :=
  fun i j => ∃ s t, s ∈ S ∧ t ∈ T ∧ Local G w s t L i j

theorem arc (h : (i,j) ∈ steps s l) : Arc s l i j := by
  induction l generalizing s with
  | nil => simp [steps] at h
  | cons x l ih =>
    rw [steps,List.mem_cons] at h
    rcases h with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨[],_,rfl⟩
    obtain ⟨a,b,eq⟩ := ih e
    exact ⟨s::a,b,by rw [List.cons_append,eq]⟩

omit [Scale A] in
theorem genuine : Sub (H₂ G w S T L) (Used G w S T) := by
  rintro i j ⟨s,t,a,b,x,_,l,_,_,_,p,e⟩
  exact ⟨s,t,.vertex x,l,a,b,rfl,p,arc (List.mem_of_mem_drop e)⟩

theorem perPair (pr : projects G (unit n) w) (un : Unique G w) (s t : Fin n) (L : Nat) :
    ∃ D : Edges n, D.length ≤ L*L ∧ ∀ i j, Local G w s t L i j → (i,j) ∈ D := by
  by_cases ex : ∃ k, Pick G w s t k
  · obtain ⟨k,p⟩ := ex
    let F := fun x (D : Edges n) => ∀ l, Pick (cut G (.vertex x)) w s t l → tailEdges s l L ⊆ D
    have each : ∀ x, ∃ D : Edges n, D.length ≤ L ∧ F x D := by
      intro x
      by_cases ok : ∃ l, Pick (cut G (.vertex x)) w s t l
      · obtain ⟨l,q⟩ := ok
        refine ⟨_,tailBound s l L,?_⟩
        intro m r
        rw [only un (cutSub _ _) r q]
        exact fun _ h => h
      exact ⟨[],Nat.zero_le _,fun l h => False.elim (ok ⟨l,h⟩)⟩
    obtain ⟨D,d,all⟩ := bundle (sites s k L) F L each
    refine ⟨D,Nat.le_trans d (Nat.mul_le_mul_right _ (siteBound _ _ _)),?_⟩
    rintro i j ⟨x,m,l,orig,mem,near,now,e⟩
    have ne : l ≠ [] := by intro z;subst l; simp [tailEdges,steps] at e
    have eq := only un (fun _ _ e => e) orig p
    subst m
    obtain ⟨_,inc,h⟩ := all x (siteMem pr p mem (liveEnd now ne) near)
    exact inc (h l now e)
  exact ⟨[],Nat.zero_le _,by rintro _ _ ⟨_,k,_,h,_⟩;exact False.elim (ex ⟨_,h⟩)⟩

/-- The actual suffix union, before symmetrization. Each ordered demand
pays for at most L relevant faults and at most L arcs apiece. -/
theorem suffixCount (pr : projects G (unit n) w) (un : Unique G w)
    (S T : Hit.V n) (L : Nat) :
    ∃ D : Edges n, D.length ≤ S.length*T.length*(L*L) ∧ ∀ i j, (i,j) ∈ D ↔ H₂ G w S T L i j := by
  classical
  let F := fun (p : Fin n × Fin n) (D : Edges n) =>
    ∀ i j, Local G w p.1 p.2 L i j → (i,j) ∈ D
  obtain ⟨D,len,h⟩ := bundle (cross S T) F (L*L) (fun p => perPair pr un p.1 p.2 L)
  rw [cross_len] at len
  let ok := fun e : Fin n × Fin n => decide (H₂ G w S T L e.1 e.2)
  refine ⟨D.filter ok,Nat.le_trans (List.length_filter_le _ _) len,?_⟩
  intro i j
  rw [List.mem_filter]
  constructor
  · exact fun e => of_decide_eq_true e.2
  intro g
  refine ⟨?_,decide_eq_true g⟩
  obtain ⟨s,t,a,b,c⟩ := g
  obtain ⟨_,inc,p⟩ := h (s,t) (cross_mem.mpr ⟨a,b⟩)
  exact inc (p i j c)
end SubsetFT.Suffix
