import Realize

/- Source diagnostic only. It is deliberately absent from the positive project.
   The price here is the bare squared vertical displacement (v4 pp.26–27).
   The proof of 6.10 uses the surcharge of Claim 6.7 on both graphs. -/
namespace PathDiscrepancy.Grid.RawDiagnostic
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def link (L m D : ℕ) (u v : Node) :=
  ∃ e ∈ lattice L m D, (u = e.1 ∧ v = target e) ∨ (v = e.1 ∧ u = target e)

def price (ψ : ℕ → R) (u v : Node) := ((anchor ψ v).2 - (anchor ψ u).2)^2

theorem example_edges {L m D r : ℕ} (l : 1 < L) (h : 4 < m) (b : 4 ≤ D)
    (hr : r = 3 ∨ r = 4) :
    link L m D (0,0) (1,1) ∧ link L m D (1,1) (0,1) ∧ link L m D (0,1) (1,r) := by
  refine ⟨⟨((0,0),1),?_,Or.inl ⟨rfl,rfl⟩⟩,⟨((0,1),0),?_,Or.inr ⟨rfl,rfl⟩⟩,
    ⟨((0,1),r-1),?_,Or.inl ⟨rfl,by simp [target];omega⟩⟩⟩ <;>
    simp only [edge_iff,mem_nodes,target] <;> omega

theorem saves {ψ : ℕ → R} {r : ℕ} (x : 0 < ψ 1-ψ 0) (y : ψ 1-ψ 0 < 1)
    (hr : r = 3 ∨ r = 4) :
    price ψ (0,0) (1,1) + (price ψ (1,1) (0,1) + price ψ (0,1) (1,r)) <
    price ψ (0,0) (1,r) := by
  have h := mul_pos x (sub_pos.mpr y)
  rcases hr with rfl | rfl <;> norm_num [price,anchor] <;> linarith only [h,y]

theorem simple (f : ℕ → ℕ) (i j n : ℕ) : (gridWalk f i j n).Nodup := by
  induction n generalizing i j with
  | zero => simp [gridWalk]
  | succ n ih =>
    rw [gridWalk,List.nodup_cons]
    exact ⟨fun h => Nat.not_succ_le_self i ((walk_stats f _ _ n).2.1 _ h),ih _ _⟩

theorem shortcut {ψ : ℕ → R} {L m D n : ℕ} {t : Node} {f : ℕ → ℕ}
    (l : 1 < L) (h : 4 < m) (b : 4 ≤ D)
    (x : 0 < ψ 1-ψ 0) (y : ψ 1-ψ 0 < 1) (r : f 0 = 3 ∨ f 0 = 4)
    (p : route (link L m D) (0,0) t (gridWalk f 0 0 (n+1))) :
    ∃ q, route (link L m D) (0,0) t q ∧ q.Nodup ∧
      cost (price ψ) q < cost (price ψ) (gridWalk f 0 0 (n+1)) := by
  have head := walk_head f 1 (f 0) n
  obtain ⟨tail,e⟩ := List.head?_eq_some_iff.mp head
  have stat := (walk_stats f 1 (f 0) n).2
  have nd := simple f 1 (f 0) n
  rw [e] at stat nd
  rw [gridWalk,Nat.zero_add (f 0),e] at p ⊢
  let s : List Node := (1,f 0)::tail
  have no (j : ℕ) : (0,j) ∉ s := fun m => Nat.not_succ_le_self 0 (stat.1 _ m)
  have diff : (1,1) ∉ s := by
    intro m
    have bad := stat.2 _ m (1,f 0) (List.mem_cons_self) rfl
    have one : 1 = f 0 := congrArg Prod.snd bad
    omega
  obtain ⟨a,c,d⟩ := example_edges l h b r
  refine ⟨(0,0)::(1,1)::(0,1)::(1,f 0)::tail,⟨rfl,?_,?_⟩,?_,?_⟩
  · simpa only [List.getLast?_cons_cons] using p.2.1
  · exact List.isChain_cons_cons.mpr ⟨a,List.isChain_cons_cons.mpr ⟨c,
      List.isChain_cons_cons.mpr ⟨d,(List.isChain_cons_cons.mp p.2.2).2⟩⟩⟩
  · change ((0,0)::(1,1)::(0,1)::s).Nodup
    refine List.nodup_cons.mpr ⟨by simp [no],List.nodup_cons.mpr
      ⟨by simp [diff],List.nodup_cons.mpr ⟨no _,nd⟩⟩⟩
  · rw [cost,cost,cost,cost]
    linarith only [saves x y r]

theorem bare {ψ : ℕ → R} {L m D : ℕ} {f : ℕ → ℕ}
    (l : 1 < L) (h : L*4 ≤ m/2) (b : 4 ≤ D)
    (shifts : ∀ i, i+1 < L → 0 < ψ (i+1)-ψ i ∧ ψ (i+1)-ψ i < 1)
    (p : picks ψ 4 L D f) :
    let path := gridWalk f 0 0 (L-1)
    ∃ t, route (link L m D) (0,0) t path ∧ path.Nodup ∧
      ∃ q, route (link L m D) (0,0) t q ∧ q.Nodup ∧ cost (price ψ) q < cost (price ψ) path := by
  have inc : ∀ i, i+1 < L → ψ i ≤ ψ (i+1) := fun i hi => (sub_pos.mp (shifts i hi).1).le
  obtain ⟨t,a,c,chain⟩ := first_half p b (by norm_num) inc (by omega) h 0 (by omega)
  have orig : route (link L m D) (0,0) t (gridWalk f 0 0 (L-1)) := by
    refine ⟨a,c,chain.imp ?_⟩
    rintro u v ⟨_,_,e,he,m,n,_⟩
    exact ⟨e,he,Or.inl ⟨m,n⟩⟩
  obtain ⟨x,y⟩ := shifts 0 l
  have up : f 0 ≤ 4 := p.small b (by norm_num) 0 l (inc 0 l)
  have low : 3 ≤ f 0 := by
    have test := ((p 0 l).2 4 b).1
    push_cast at test
    have r : |(4:R)+(ψ 1-ψ 0)-4| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have bound := (abs_lt.mp (test.trans_lt r)).1
    by_contra! lt
    have le : (f 0:R) ≤ 2 := by exact_mod_cast (show f 0 ≤ 2 by omega)
    linarith
  refine ⟨t,orig,simple _ _ _ _,?_⟩
  rw [show L-1 = L-2+1 by omega] at orig ⊢
  exact shortcut l (by omega) b x y (by omega) orig
open PathDiscrepancy.Grid.Dyadic

/-- The lower-left start and direction 4 occur in the full CP15 grid, for every
    admissible sample. The claim concerns the unselected family on p.27. -/
theorem actual {k : ℕ} (hk : 32 ≤ k) (s : Sample R k) :
    ∃ i < number k, start k i = 0 ∧ direction R k i = 4 ∧
      let path := walks (layers k) (start k) s.f i
      let a := link (layers k) (height k) (4*cap k)
      ∃ t, route a (0,0) t path ∧ path.Nodup ∧
        ∃ q, route a (0,0) t q ∧ q.Nodup ∧ cost (price s.ψ) q < cost (price s.ψ) path := by
  let i := 3*mesh k
  have cap4 : 4 ≤ cap k := by
    have : 1 ≤ k^2 := Nat.pow_pos (by omega)
    unfold cap
    omega
  have below : i < count k := Nat.lt_succ_of_le
    (Nat.mul_le_mul_right (mesh k) (show 3 ≤ cap k - 1 by omega))
  obtain ⟨l,cp,_⟩ := live hk
  have inside : i < number k := below.trans_le
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) cp))
  have st : start k i = 0 := Nat.div_eq_of_lt below
  have dr : direction R k i = 4 := by
    rw [direction,Nat.mod_eq_of_lt below]
    have pos : (0:R) < mesh k := Nat.cast_pos.mpr (mesh_bounds hk).1
    unfold i
    push_cast
    rw [mul_div_cancel_right₀ _ pos.ne']
    norm_num
  have big : 4 ≤ 4 * cap k := by omega
  have budget : layers k * 4 ≤ height k / 2 := by
    have le := Nat.mul_le_mul_left (layers k) cap4
    rw [height,mul_assoc]
    omega
  have wide := (s.nearest i inside).widen (by omega : cap k ≤ 4*cap k)
    (direction_bound hk i) (fun j hj => (sub_pos.mp (s.shifts j hj).1).le)
  rw [dr] at wide
  refine ⟨i,inside,st,dr,?_⟩
  dsimp only [walks]
  rw [st]
  exact bare l budget big s.shifts wide

theorem every (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : ℕ) (ha : 5 ≤ a) :
    let k := 2^a
    let s := Net.sample R a ha
    ∃ i < number k, start k i = 0 ∧ direction R k i = 4 ∧
      let path := walks (layers k) (start k) s.f i
      let a := link (layers k) (height k) (4*cap k)
      ∃ t, route a (0,0) t path ∧ path.Nodup ∧
        ∃ q, route a (0,0) t q ∧ q.Nodup ∧ cost (price s.ψ) q < cost (price s.ψ) path :=
  actual (Nat.pow_le_pow_right (by decide : 0 < 2) ha) (Net.sample R a ha)

#check every
#print axioms every
#print axioms actual
end PathDiscrepancy.Grid.RawDiagnostic
