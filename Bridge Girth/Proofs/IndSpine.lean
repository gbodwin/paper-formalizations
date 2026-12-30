import IndFloor
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}
variable {B : ∀ d, Row C G o d} {F : V × V → Piece V}
variable {A : List (V × V)} {W : ∀ d, Row (prices s f) G o d}

def spine (m : Nat) := (List.range m).map (fun i => (i,i+1))

theorem spinePath (m : Nat) : Path (spine m) 0 m (spine m) := by
  induction m with
  | zero => exact .nil _
  | succ i ih =>
    have eq : spine (i+1)=spine i++[(i,i+1)] := by simp [spine,List.range_succ]
    rw [eq]
    exact (ih.change (fun _ j => List.mem_append_left _ j)).join
      (.step (by simp) (.nil _))

theorem spineAll {H l : Arcs} (a : H.Sublist (spine n)) (b : Path H 0 n l) :
    spine n ⊆ H := by
  intro e i
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
  have lt := List.mem_range.mp j
  apply b.subset
  apply b.cross (List.range (x+1)) (by simp) (by simp;omega)
  intro t m g k
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp (a.subset m)
  simp only [List.mem_range] at g k
  have eq : x=u := by omega
  rw [eq]

theorem spineFloor (u : DenseScale s) (dp : DP s (attained s) n p k) (fit : p≤n*n)
    (hp : 1≤p) : n≤k+1 := by
  cases n with
  | zero => omega
  | succ n =>
    have nd : (spine n).Nodup := mapDistinct List.nodup_range
      (fun _ _ _ _ eq => (Prod.mk.inj eq).1)
    have v : Within (spine n) (List.range (n+1)) := by
      intro e i
      obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
      have := List.mem_range.mp j
      simp;omega
    have w : Within [(0,n)] (List.range (n+1)) := by
      intro e i;obtain rfl := List.mem_singleton.mp i;simp
    obtain ⟨b,i⟩ := u.unit
    obtain ⟨H,h,r,t⟩ := atMost dp fit nd (by simp) v w hp (unitPos u i _)
    obtain ⟨_,g,_⟩ := r (0,n) (by simp) _ (spinePath n)
    have le := Nat.le_trans (nd.length_le_of_subset (spineAll h g)) t
    simpa [spine] using le

theorem vacuous (dp : DP s (attained s) n p k) (fit : n*n<p) : k=0 := by
  apply Nat.eq_zero_of_le_zero
  apply dp.2
  intro G D _ _ nd _ v eq _
  have a : D ⊆ square (List.range n) := fun _ i => squareMem.mpr (v _ i)
  have b := nd.length_le_of_subset a
  rw [eq,squareSize,List.length_range] at b
  omega

end Bridge.Clean.Distance
