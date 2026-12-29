import SubsetFT.Separator
namespace SubsetFT.Halving
open Select Std Scale
variable {n : Nat} {s t x y z r : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p : Fin n → Fin n}

/-- Record the children of all light edges on the root path. -/
def marks (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n) (x v : Fin n) :=
  Below G w s p v x ∧ ∃ u, tree G p u v ∧ Below G w s p u v ∧
    2*(branch G w s p v).length ≤ (branch G w s p u).length

theorem extend (xy : Below G w s p x y) (m : marks G w s p x z) : marks G w s p y z :=
  ⟨m.1.trans xy,m.2⟩

theorem convex (xy : Below G w s p x y) (yz : Below G w s p y z)
    (eq : marks G w s p x = marks G w s p z) : marks G w s p x = marks G w s p y := by
  funext t
  exact propext ⟨extend xy,fun m => eq.symm ▸ (extend yz m : marks G w s p z t)⟩

theorem cross (xy : Below G w s p x y) (e : tree G p x y)
    (ne : marks G w s p x ≠ marks G w s p y) :
    2*(branch G w s p y).length ≤ (branch G w s p x).length := by
  apply Nat.le_of_not_gt
  intro large
  apply ne
  funext v
  apply propext
  refine ⟨extend xy,?_⟩
  rintro ⟨⟨a,b,sv,q,m⟩,u,f,uv,l⟩
  cases q with
  | nil =>
    obtain rfl := f.2.symm.trans e.2
    exact False.elim (Nat.not_le_of_gt large l)
  | @step j _ _ q g =>
    obtain rfl := g.2.symm.trans e.2
    rw [← assoc] at m
    exact ⟨⟨_,_,sv,q,sv.1.append (q.mono (fun _ _ d => d.1)),
      fun _ h => (shift _ _ _).mp (m.2 (.step h g.1))⟩,u,f,uv,l⟩

theorem sameTier (xy : Below G w s p x y) (eq : tier G w s p x = tier G w s p y) :
    marks G w s p x = marks G w s p y := by
  obtain ⟨a,b,h,q,m⟩ := xy
  induction q with
  | nil => rfl
  | @step u v d q e ih =>
    rw [← assoc] at m
    have b : Best G w s u (a+d) :=
      ⟨h.1.append (q.mono (fun _ _ j => j.1)),fun _ g => (shift _ _ _).mp (m.2 (.step g e.1))⟩
    have xu : Below G w s p x u := ⟨_,_,h,q,b⟩
    have uv : Below G w s p u v := ⟨_,_,b,singleArc e,m⟩
    have l := monoTier xu
    have k := monoTier uv
    have same : tier G w s p v = tier G w s p u := by omega
    have first : marks G w s p x = marks G w s p u := by apply ih <;> first | assumption | omega
    rw [first]
    apply Classical.byContradiction
    intro ne
    have small := cross uv e ne
    have lo := Nat.log2_self_le (Nat.ne_of_gt (List.length_pos_of_mem (member_branch.mpr (selfEnd uv))))
    unfold tier at same
    rw [same] at lo
    have hi := Nat.lt_log2_self (n := (branch G w s p u).length)
    rw [Nat.pow_succ] at hi
    omega

/-- Equal labels cannot fork, as two children cannot both exceed half. -/
theorem chain (pos : Positive G w) (rx : Below G w s p r x) (ry : Below G w s p r y)
    (eq : marks G w s p x = marks G w s p y) : Below G w s p x y ∨ Below G w s p y x := by
  by_cases xy : Below G w s p x y
  · exact .inl xy
  by_cases yx : Below G w s p y x
  · exact .inr yx
  obtain ⟨v,⟨no,u,_,ux,e,uv⟩,vy⟩ := side_cover rx ry yx
  have ux' : ¬ Below G w s p x u := fun xu => xy ((xu.trans uv).trans vy)
  obtain ⟨j,⟨nj,i,ui,iu,f,ij⟩,jx⟩ := side_cover ux.self ux ux'
  have id := Select.antisymm pos ui iu
  subst i
  have nv : ¬ Below G w s p v u := fun vu => no (vu.trans ux)
  have dis : ∀ t, Below G w s p v t → Below G w s p j t → False := by
    intro t vt jt
    have a : Side G w s p u u v := ⟨nv,u,ux.self,ux.self,e,uv⟩
    have b : Side G w s p u u j := ⟨nj,u,ux.self,ux.self,f,ij⟩
    have kj : v = j := (vt.compare jt).elim (side_unique a b) (fun h => (side_unique b a h).symm)
    exact no (kj.symm ▸ jx)
  have nd : (branch G w s p v ++ branch G w s p j).Nodup :=
    List.pairwise_append.mpr ⟨branch_nd,branch_nd,fun _ a i b h =>
      dis i (member_branch.mp (h ▸ a)) (member_branch.mp b)⟩
  have sub : branch G w s p v ++ branch G w s p j ⊆ branch G w s p u := by
    intro i hi
    apply member_branch.mpr
    rcases List.mem_append.mp hi with a|a
    · exact uv.trans (member_branch.mp a)
    exact ij.trans (member_branch.mp a)
  have l := nd.length_le_of_subset sub
  rw [List.length_append] at l
  by_cases light : 2*(branch G w s p v).length ≤ (branch G w s p u).length
  · have h : marks G w s p y v := ⟨vy,u,e,uv,light⟩
    rw [← eq] at h
    exact False.elim (no h.1)
  have h : marks G w s p x j := ⟨jx,u,f,ij,by omega⟩
  rw [eq] at h
  exact False.elim (dis _ vy h.1)

/-- L375–380. One partition with both the parent-relative halving
condition and the rounded intersection bound, on every rooted subtree. -/
theorem partition (pos : Positive G w) (root : Below G w s p r r) :
    let B := Below G w s p
    let N := fun x => (branch G w s p x).length
    ∃ L : Fin n → Fin n,
      (∀ x, B x x → B x (L x) ∧ L (L x) = L x) ∧
      (∀ x y z, B x y → B y z → L x = L z → L x = L y) ∧
      (∀ x y, B x y → tree G p x y → L x ≠ L y → 2*N y ≤ N x) ∧
      (∀ y, Side G w s p r (L r) y → 2*N y ≤ N r) ∧
      Intersections B L := by
  intro B N
  let M := marks G w s p
  have each : ∀ x, ∃ z, B x x → B x z ∧ M x = M z ∧
      ∀ y, B x y → M x = M y → B y z := by
    intro x
    by_cases h : B x x
    · let P := fun z i => B x z ∧ M x = M z ∧ i = N z
      obtain ⟨z,_,_,⟨xz,hz,rfl⟩,le⟩ := minimum (List.finRange n) P
        (fun _ _ c a => ⟨c,a,fun _ b => Nat.le_of_eq (a.2.2.trans b.2.2.symm)⟩)
        ⟨x,List.mem_finRange _,_,h,rfl,rfl⟩
      refine ⟨z,fun _ => ⟨xz,hz,?_⟩⟩
      intro y xy hy
      rcases chain pos xy xz (hy.symm.trans hz) with yz|zy
      · exact yz
      by_cases eq : z = y
      · exact eq ▸ selfEnd xz
      exact False.elim (Nat.not_le_of_gt (strict pos zy eq) (le y (List.mem_finRange _) _ ⟨xy,hy,rfl⟩))
    exact ⟨x,fun e => False.elim (h e)⟩
  let L := fun x => Classical.choose (each x)
  have spec : ∀ x, B x x → B x (L x) ∧ M x = M (L x) ∧
      ∀ y, B x y → M x = M y → B y (L x) := fun x => Classical.choose_spec (each x)
  have label : ∀ x y, B x y → (L x = L y ↔ M x = M y) := by
    intro x y xy
    obtain ⟨_,a,b⟩ := spec x xy.self
    obtain ⟨_,c,d⟩ := spec y (selfEnd xy)
    exact ⟨fun e => a.trans ((congrArg M e).trans c.symm),fun e =>
      Select.antisymm pos (d _ (b _ xy e) (e.symm.trans a))
        (b _ (xy.trans (spec y (selfEnd xy)).1) (e.trans c))⟩
  have cut : ∀ x y, B x y → tree G p x y → L x ≠ L y → 2*N y ≤ N x :=
    fun x y xy e ne => cross xy e (fun k => ne ((label x y xy).mpr k))
  refine ⟨L,?_,?_,cut,?_,?_⟩
  · intro x h
    obtain ⟨a,b,_⟩ := spec x h
    exact ⟨a,((label _ _ a).mpr b).symm⟩
  · intro x y z xy yz eq
    exact (label x y xy).mpr (convex xy yz ((label _ _ (xy.trans yz)).mp eq))
  · rintro y ⟨no,x,rx,xl,e,xy⟩
    have k := (label _ _ rx).mpr (convex rx xl (spec r root).2.1)
    have ne : L x ≠ L y := fun eq =>
      no (by rw [k,eq];exact (spec y (selfEnd xy)).1)
    exact Nat.le_trans (cut x y xy e ne)
      (branch_nd.length_le_of_subset (fun _ m => member_branch.mpr (rx.trans (member_branch.mp m))))
  intro t
  have pick : ∀ i : Fin (height n), ∃ z, ∀ x, B x t →
      tier G w s p x = i.val → z = L x := by
    intro i
    by_cases k : ∃ x, B x t ∧ tier G w s p x = i.val
    · obtain ⟨x,a,b⟩ := k
      refine ⟨L x,?_⟩
      intro y d e
      rcases a.compare d with xy|yx
      · exact (label _ _ xy).mpr (sameTier xy (b.trans e.symm))
      · exact ((label _ _ yx).mpr (sameTier yx (e.trans b.symm))).symm
    exact ⟨s,fun x a b => False.elim (k ⟨x,a,b⟩)⟩
  refine ⟨(List.finRange (height n)).map (fun i => Classical.choose (pick i)),by simp,?_⟩
  intro x a
  let i : Fin (height n) := ⟨_,tier_bound a⟩
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,Classical.choose_spec (pick i) x a rfl⟩
end SubsetFT.Halving
