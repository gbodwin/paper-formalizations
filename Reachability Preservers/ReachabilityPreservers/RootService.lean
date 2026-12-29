import ReachabilityPreservers.Shortcut
namespace ReachabilityPreservers.MDGC
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G P A Q : Graph V} {r : V} {h J F c : ℕ}

/-- The two directed metric height reductions. Only endpoints of
demands routed through the root in the competitor are required. -/
def Height (G P : Graph V) (h J : ℕ) :=
  ∀ Q ⊆ Density.active G P, ∀ r, ∀ A ⊆ G, 0 < (fans A Q r).card →
  ∃ i j, i+j ≤ J*A.card ∧
    Short G false h r (fun v => v ∈ (fans A Q r).image Prod.fst) i ∧
    Short G true h r (fun v => v ∈ (fans A Q r).image Prod.snd) j

theorem lift_pair (ht : Height G P h J) (sub : Q ⊆ Density.active G P) (a : A ⊆ G)
    (p : 0 < (fans A Q r).card) : ∃ u, shape u = pattern G r h ∧ nested 1 u ∧
    ((fans A Q r).card:ℚ) ≤ funds u Q ∧ bill u ≤ ↑(J*A.card) := by
  obtain ⟨i,j,b,e,f⟩ := ht Q sub r A a p
  obtain ⟨x,ex,nx,kx,sx⟩ := embed e
  obtain ⟨y,ey,ny,ky,sy⟩ := embed f
  let t := Tree.fork x y
  have nt : nested 1 t := ⟨nx,ny⟩
  refine ⟨t,by simp only [t,shape,pattern,ex,ey],nt,?_,?_⟩
  · unfold funds
    let z := fun w : V × V => min (load (false,w.1) 1 t) (load (true,w.2) 1 t)
    calc
      _ = ∑ _ ∈ fans A Q r, (1:ℚ) := by simp
      _ ≤ ∑ w ∈ fans A Q r, z w := by
        apply sum_le_sum
        intro w m
        exact le_min (le_min le_rfl ((sx _ (mem_image_of_mem _ m)).trans
          (le_add_of_nonneg_right (nonneg_load zero_le_one ny _))))
          (le_min le_rfl ((sy _ (mem_image_of_mem _ m)).trans
          (le_add_of_nonneg_left (nonneg_load zero_le_one nx _))))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        le_min (nonneg_load zero_le_one nt _) (nonneg_load zero_le_one nt _))
  change bill x + bill y ≤ _
  exact (add_le_add kx ky).trans (by exact_mod_cast b)

abbrev Solutions (V : Type*) := Graph V → V → Tree V
variable {X : Solutions V}

/-- Return a bounded blank assignment when the LP is infeasible. -/
def Solver (G P : Graph V) (h : ℕ) (X : Solutions V) :=
  ∀ Q ⊆ Density.active G P, Q.Nonempty → ∀ r, shape (X Q r) = pattern G r h ∧ nested 1 (X Q r) ∧
    ((∃ t, Feasible (pattern G r h) t Q) → Optimal (pattern G r h) (X Q r) Q)

def result (X : Solutions V) (h : ℕ) (Q : Graph V) (r : V) :=
  round (conditional 1 (X Q r)) h Q

theorem nodes (sol : Solver G P h X) (sub : Q ⊆ Density.active G P) (ne : Q.Nonempty) (r : V) (j : ℕ) :
    size (repeatAt (conditional 1 (X Q r)) h j) ≤
      count h*(2*(3*(Fintype.card V+1))^h+1+1)+1 := by
  obtain ⟨e,m,_⟩ := sol Q sub ne r
  obtain ⟨_,v,k⟩ := pattern_spec G r h
  rw [← e] at v k
  obtain ⟨ok,_,l⟩ := conditional_ok m v
  rw [(repeated ok j).2.2,l]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right k _)) _

theorem fixed_root (ht : Height G P h J) (sol : Solver G P h X) (sub : Q ⊆ Density.active G P)
    (ne : Q.Nonempty) (big : loss h Q.card*J ≤ F) : rooted G Q F (result X h Q) := by
  intro r A m p
  obtain ⟨u,e,y,z,k⟩ := lift_pair ht sub m p
  obtain ⟨l,n,f⟩ := sol Q sub ne r
  have opt := f ⟨u,e,y,(show (1:ℚ) ≤ (fans A Q r).card by exact_mod_cast p).trans z⟩
  obtain ⟨s,v,_⟩ := pattern_spec G r h
  rw [← l] at s v
  obtain ⟨ok,eq,_⟩ := conditional_ok n v
  have norm : 1 ≤ total (conditional 1 (X Q r)) Q := by rw [funds_eq n]; exact opt.1.2.2
  have sound := sound_conditional s 1
  have pos := paid ok sound norm (fun _ b => (mem_filter.mp (sub b)).2)
  have bound : cost (conditional 1 (X Q r))*(fans A Q r).card ≤
      ↑(J*A.card)*total (conditional 1 (X Q r)) Q := by
    rw [eq]
    exact ((compare opt e y p z).trans k).trans (le_mul_of_one_le_right (by positivity) norm)
  obtain ⟨a,b⟩ := relative ok sound norm pos bound
  rw [← mul_assoc (loss _ _) J] at b
  exact ⟨a,b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big))⟩

def family (X : Solutions V) (h : ℕ) : Rounding.Trees V :=
  fun Q => Multiset.replicate 1 (result X h Q)

theorem junctions (ht : Height G P h J) (sol : Solver G P h X)
    (big : loss h (Fintype.card V ^ 2)*J ≤ F) (c : ℕ) :
    Rounding.Junctions G P (family X h) c F := by
  refine ⟨fun _ => by simp [family],fun Q sub ne => ?_⟩
  have b : loss h Q.card*J ≤ F := by
    apply le_trans _ big
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left 2 (Thin.cap Q))) _) _))
  rw [family,Rounding.no_loss _ (fixed_root ht sol sub ne b),mul_zero]
  exact Nat.zero_le _
end ReachabilityPreservers.MDGC
