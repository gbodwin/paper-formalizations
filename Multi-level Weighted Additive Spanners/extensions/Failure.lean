import LayerCount
namespace Layer
open MLWAS Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

variable {U : Type} {G : Graph U} {A : Family U} {D : Finset (Sym2 U)} {H K : Edges U}

/-- Legal executions quantify over arbitrary pair order, orientation,
    and shortest path tie choices. Each pair is used exactly once. -/
inductive Process (G : Graph U) (A : Family U) :
    Edges U → Finset (Sym2 U) → Edges U → Prop where
  | stop (H : Edges U) : Process G A H ∅ H
  | next {H K F : Edges U} {x y : U} {d : ℕ} {D : Finset (Sym2 U)} :
      s(x,y) ∉ D → F ⊆ G.E → Trace G x y d F → Short G x y d →
      Process G A (buy G A H F x y d) D K → Process G A H (insert s(x,y) D) K
  | skip {H K : Edges U} {x y : U} {D : Finset (Sym2 U)} :
      s(x,y) ∉ D → (¬∃ d, Walk G G.E x y d) →
      Process G A H D K → Process G A H (insert s(x,y) D) K

def requests (S : Finset U) : Finset (Sym2 U) :=
  ((S ×ˢ S).filter fun a => a.1 ≠ a.2).image fun a => s(a.1,a.2)

theorem extend (G : Graph U) (A : Family U) (H : Edges U) (D : Finset (Sym2 U)) :
    ∃ K, Process G A H D K ∧ H ⊆ K := by
  induction D using Finset.induction_on generalizing H with
  | empty => exact ⟨_,.stop _,Subset.rfl⟩
  | @insert e D n ih =>
    induction e using Sym2.ind with
    | _ x y =>
      by_cases h : ∃ d, Walk G G.E x y d
      · obtain ⟨d,F,sub,t,s⟩ := shortest h
        obtain ⟨K,p,i⟩ := ih (buy G A H F x y d)
        exact ⟨_,.next n sub t s p,Subset.trans
          (by unfold buy; split; exact subset_union_left; exact Subset.rfl) i⟩
      obtain ⟨K,p,i⟩ := ih H
      exact ⟨_,.skip n h p,i⟩

def demand (j : J l) := s(src j.1,finish j)

theorem diff : Function.Injective (demand (l := l)) := by
  intro i j e
  rcases Sym2.eq_iff.mp e with a|b
  · exact distinct (Prod.ext a.1 a.2)
  exact (no_reverse i j (Prod.ext b.1 b.2)).elim

theorem valid_job (i : J l) : demand i ∈ requests (terms l) := by
  obtain ⟨a,b,c⟩ := legal i
  exact mem_image.mpr ⟨pair i,mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,c⟩,rfl⟩

theorem append_rest {H K : Edges (V l)} {A : Finset (J l)} (p : Sequence l H A K)
    (D : Finset (Sym2 (V l))) (h : A.image demand ⊆ D) :
    ∃ F, Process (graph l) (family l) H D F ∧ K ⊆ F := by
  induction p generalizing D with
  | stop => exact extend .. 
  | @take H K A j n _ _ ih =>
    have m : demand j ∈ D := h (mem_image_of_mem _ (mem_insert_self ..))
    have sub : A.image demand ⊆ D.erase (demand j) := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact mem_erase.mpr ⟨fun e => n (diff e ▸ ha),
        h (mem_image_of_mem _ (mem_insert_of_mem ha))⟩
    obtain ⟨F,r,b⟩ := ih _ sub
    obtain ⟨s,t,u,_⟩ := spec j
    have q : Process (graph l) (family l) H (insert (demand j) (D.erase (demand j))) F :=
      .next (notMem_erase _ _) s t u r
    rw [insert_erase m] at q
    exact ⟨_,q,b⟩

theorem bad_execution (hl : 2 ≤ l) :
    ∃ H F, Phase (graph l) (printed (graph l) (terms l)) univ (family l) H ∧
      Process (graph l) (family l) H (requests (terms l)) F ∧ 4*l^8*(l-1) ≤ F.card := by
  obtain ⟨H,p,h⟩ := phase hl
  obtain ⟨K,r,b,_⟩ := build (H := H) univ
    (fun i _ a e => (h i.1 i.2.1 a e).elim)
  obtain ⟨F,proc,sub⟩ := append_rest r (requests (terms l)) (by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact valid_job i)
  rw [threshold]
  exact ⟨H,F,p,proc,lower (fun j => (b j (mem_univ _)).trans sub)⟩

theorem not_uniform (c N : ℕ) :
    ∃ l : ℕ, 2 ≤ l ∧ N ≤ Fintype.card (V l) ∧
      ∃ H F, Phase (graph l) (printed (graph l) (terms l)) univ (family l) H ∧
      Process (graph l) (family l) H (requests (terms l)) F ∧
      (c:ℝ)*Fintype.card (V l)*(graph l).W*Real.sqrt (terms l).card < F.card := by
  let l := 2601*c^2+N+2
  have hl : 2 ≤ l := by unfold l; omega
  have big : N ≤ Fintype.card (V l) := by
    rw [vertices]
    have b := Nat.pow_le_pow_right (show 0 < l by omega) (by decide : 1 ≤ 5)
    rw [pow_one] at b
    unfold l at *
    omega
  obtain ⟨H,F,a,b,e⟩ := bad_execution hl
  exact ⟨l,hl,big,H,F,a,b,(scale_failure c (by unfold l; omega) hl).trans_le
    (Nat.cast_le.mpr e)⟩

end
end Layer


namespace Layer
open MLWAS Finset
open scoped Classical
theorem maximum {l : ℕ} (hl : 2 ≤ l) :
    ∃ e ∈ (graph l).E, (graph l).w e = (graph l).W := by
  have h : 0 < l := by omega
  let x : X l := (⟨0,by positivity⟩,⟨0,by positivity⟩)
  refine ⟨s(none,src x),spoke hl _,?_⟩
  rw [valueW,thick,gap]
  change max (if min (2*l) 0 < 2*l then l else 1) (2*l-0 + (0-2*l)) = 2*l
  split <;> omega

theorem connected {l : ℕ} (hl : 2 ≤ l) (x y : V l) :
    ∃ d, Walk (graph l) (graph l).E x y d := by
  have h (z : V l) : ∃ d, Walk (graph l) (graph l).E none z d := by
    cases z with
    | none => exact ⟨_,.nil _⟩
    | some u => exact ⟨_,.edge (spoke hl u)⟩
  obtain ⟨_,p⟩ := h x
  obtain ⟨_,q⟩ := h y
  exact ⟨_,p.rev.append q⟩
end Layer
