import Blocks
set_option autoImplicit false
namespace Bridge.Clean
variable {X Y Z : Type}

/-- Remove low-mass labels from both sides. Deleted incidences are charged
only once, at the first deletion that touches them. -/
theorem peel (f : X → Y) (g : X → Z) (a b : Nat)
    (s : List X) (ys : List Y) (zs : List Z)
    (fy : ∀ x ∈ s, f x ∈ ys) (gz : ∀ x ∈ s, g x ∈ zs) :
    ∃ u ll rr, List.Sublist u s ∧ List.Sublist ll ys ∧ List.Sublist rr zs ∧
      s.length ≤ u.length + ys.length * a + zs.length * b ∧
      (∀ x ∈ u, f x ∈ ll) ∧ (∀ x ∈ u, g x ∈ rr) ∧
      (∀ y ∈ ll, a < mass u f y) ∧ (∀ z ∈ rr, b < mass u g z) := by
  classical
  by_cases left : ∃ y ∈ ys, mass s f y ≤ a
  · obtain ⟨y,mem,small⟩ := left
    let t := select s (fun x => f x ≠ y)
    have idn : mass s f y + t.length = s.length := part s (fun x => f x = y)
    have len : (ys.erase y).length + 1 = ys.length := by
      rw [List.length_erase_of_mem mem]
      have := List.length_pos_of_mem mem
      omega
    have fit : ∀ x ∈ t, f x ∈ ys.erase y := by
      intro x hx
      obtain ⟨hs,ne⟩ := sel.mp hx
      exact (List.mem_erase_of_ne ne).mpr (fy x hs)
    obtain ⟨u,l,r,ut,ll,rr,cost,rest⟩ :=
      peel f g a b t (ys.erase y) zs fit (fun x hx => gz x (sel.mp hx).1)
    refine ⟨u,l,r,ut.trans sub,ll.trans List.erase_sublist,rr,?_,rest⟩
    rw [← len,Nat.succ_mul]; omega
  by_cases right : ∃ z ∈ zs, mass s g z ≤ b
  · obtain ⟨z,mem,small⟩ := right
    let t := select s (fun x => g x ≠ z)
    have idn : mass s g z + t.length = s.length := part s (fun x => g x = z)
    have len : (zs.erase z).length + 1 = zs.length := by
      rw [List.length_erase_of_mem mem]
      have := List.length_pos_of_mem mem
      omega
    have fit : ∀ x ∈ t, g x ∈ zs.erase z := by
      intro x hx
      obtain ⟨hs,ne⟩ := sel.mp hx
      exact (List.mem_erase_of_ne ne).mpr (gz x hs)
    obtain ⟨u,l,r,ut,ll,rr,cost,rest⟩ :=
      peel f g a b t ys (zs.erase z) (fun x hx => fy x (sel.mp hx).1) fit
    refine ⟨u,l,r,ut.trans sub,ll,rr.trans List.erase_sublist,?_,rest⟩
    rw [← len,Nat.succ_mul]; omega
  exact ⟨s,ys,zs,List.Sublist.refl _,List.Sublist.refl _,List.Sublist.refl _,by omega,
    fy,gz,fun y hy => Nat.lt_of_not_ge (fun le => left ⟨y,hy,le⟩),
    fun z hz => Nat.lt_of_not_ge (fun le => right ⟨z,hz,le⟩)⟩
termination_by ys.length + zs.length
decreasing_by all_goals omega

def width (T n : Nat) := T/n + 1
def floorMass (T n : Nat) := T/(32*n)

theorem room {n T : Nat} (hn : 0 < n) : T ≤ n * width T n :=
  Nat.le_of_lt (Nat.lt_mul_div_succ T hn)

theorem payment {p n : Nat} (le : p ≤ n) (T : Nat) : 32 * (p * floorMass T n) ≤ T := by
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 le)) (Nat.mul_div_le _ _)

theorem ratio {T n : Nat} (hn : 0 < n) : width T n ≤ 32 * (floorMass T n + 1) := by
  have lt := Nat.lt_mul_div_succ T (Nat.mul_pos (by decide : 0 < 32) hn)
  unfold width floorMass
  apply (Nat.div_lt_iff_lt_mul hn).mpr
  rw [Nat.mul_right_comm 32 _ n]
  exact lt

structure Eligible (s : List X) (f : X → Y) (l : List Y) (n T : Nat) : Prop where
  nd : l.Nodup
  budget : l.length ≤ n
  cover : ∀ x ∈ s, f x ∈ l
  bounds : ∀ y ∈ l, floorMass T n < mass s f y ∧ mass s f y ≤ width T n

/-- The argument uses arbitrary incidence objects. Each side has an ordered
partition into fibers. The initial list may already have lost half its size. -/
theorem both {s : List X} {f : X → Y} {g : X → Z} {R S : X → X → Prop}
    {ys : List Y} {zs : List Z} {T : Nat}
    (nd : s.Nodup) (dy : ys.Nodup) (dz : zs.Nodup)
    (py : 0 < ys.length) (pz : 0 < zs.length)
    (fy : ∀ x ∈ s, f x ∈ ys) (gz : ∀ x ∈ s, g x ∈ zs)
    (left : Side s f R) (right : Side s g S) (upper : s.length ≤ T) (half : T ≤ 2*s.length) :
    ∃ u l r, List.Sublist u s ∧ T ≤ 16*u.length ∧
      Eligible u (tag s f R (width T ys.length)) l ys.length T ∧
      Eligible u (tag s g S (width T zs.length)) r zs.length T := by
  have pc : 0 < width T ys.length := Nat.zero_lt_succ _
  have qc : 0 < width T zs.length := Nat.zero_lt_succ _
  obtain ⟨ll,t,dl,bl,ts,ht,ft⟩ := left.sample dy fy pc (Nat.le_trans upper (room py))
    (List.Sublist.refl _)
  obtain ⟨rr,v,dr,br,vt,hv,gv⟩ := right.sample dz gz qc (Nat.le_trans upper (room pz)) ts
  obtain ⟨u,l,r,uv,ls,rs,cost,fu,gu,fl,gl⟩ :=
    peel _ _ (floorMass T ys.length) (floorMass T zs.length) v ll rr
      (fun x hx => ft x (vt.subset hx)) gv
  have us := uv.trans (vt.trans ts)
  refine ⟨u,l,r,us,?_,⟨ls.nodup dl,Nat.le_trans ls.length_le bl,fu,?_⟩,
    ⟨rs.nodup dr,Nat.le_trans rs.length_le br,gu,?_⟩⟩
  · have cl := payment bl T
    have cr := payment br T
    omega
  · exact fun y hy => ⟨fl y hy,Nat.le_trans (mono us) (left.cap nd pc y)⟩
  · exact fun z hz => ⟨gl z hz,Nat.le_trans (mono us) (right.cap nd qc z)⟩
end Bridge.Clean
