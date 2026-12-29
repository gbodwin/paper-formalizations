import SubsetFT.Bound
namespace SubsetFT
open Std Scale
variable {n : Nat} {s t u v x y z : Fin n} {p : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G : Rel n} {w : Cost n A}

def Below (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n) (x y : Fin n) :=
  ∃ a b, Best G w s x a ∧ Walk (tree G p) w x y b ∧ Best G w s y (a+b)

theorem Below.trans (h : Below G w s p x y) (k : Below G w s p y z) :
    Below G w s p x z := by
  obtain ⟨a,b,hx,q,hy⟩ := h
  obtain ⟨c,d,hy',r,hz⟩ := k
  rw [hy'.unique hy,assoc] at hz
  exact ⟨_,_,hx,q.append r,hz⟩

theorem Below.self (h : Below G w s p x y) : Below G w s p x x := by
  obtain ⟨a,_,hx,_⟩ := h
  exact ⟨a,0,hx,.nil,by rw [add_zero]; exact hx⟩

theorem Below.compare (h : Below G w s p x v) (k : Below G w s p y v) :
    Below G w s p x y ∨ Below G w s p y x := by
  obtain ⟨a,b,hx,q,hv⟩ := h
  induction q with
  | nil => exact .inr k
  | @step u v b q e ih =>
    obtain ⟨c,d,hy,r,hv'⟩ := k
    cases r with
    | nil => exact .inl ⟨_,_,hx,.step q e,hv⟩
    | @step u' _ d r e' =>
      have eq := e.2.symm.trans e'.2
      subst u'
      rw [← assoc] at hv hv'
      have ax := hx.1.append (q.mono (G := G) (fun _ _ j => j.1))
      have ay := hy.1.append (r.mono (G := G) (fun _ _ j => j.1))
      exact ih ⟨c,d,hy,r,ay,fun _ z => (shift _ _ _).mp (hv'.2 (.step z e.1))⟩
        ⟨ax,fun _ z => (shift _ _ _).mp (hv.2 (.step z e.1))⟩

open Classical in
noncomputable def branch (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (x : Fin n) := (List.finRange n).filter fun z => decide (Below G w s p x z)

noncomputable def tier (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (x : Fin n) := (branch G w s p x).length.log2

def Rare (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (x v : Fin n) := Below G w s p x v ∧
      ∀ y, Below G w s p x y → Below G w s p y v → tier G w s p y = tier G w s p x → x = y

theorem rare_unique (h : Rare G w s p x v) (k : Rare G w s p y v)
    (eq : tier G w s p x = tier G w s p y) : x = y := by
  rcases h.1.compare k.1 with z|z
  · exact h.2 y z k.1 eq.symm
  · exact (k.2 x z h.1 eq).symm

omit [Scale A] in
theorem member_branch : z ∈ branch G w s p x ↔ Below G w s p x z := by simp [branch]

omit [Scale A] in
theorem branch_nd : (branch G w s p x).Nodup :=
  (List.nodup_finRange n).sublist List.filter_sublist

omit [Scale A] in
theorem tier_bound (h : Below G w s p x y) : tier G w s p x < n.log2+1 := by
  classical
  have len := List.length_filter_le (fun z => decide (Below G w s p x z)) (List.finRange n)
  rw [List.length_finRange] at len
  have pos := List.length_pos_of_mem (member_branch.mpr h)
  exact (Nat.log2_lt (Nat.ne_of_gt pos)).mpr (Nat.lt_of_le_of_lt len Nat.lt_log2_self)

theorem branches_meet (xy : Below G w s p x y) (xz : Below G w s p x z)
    (hy : tier G w s p y = tier G w s p x) (hz : tier G w s p z = tier G w s p x)
    (yv : Below G w s p y v) (zt : Below G w s p z t) :
    Below G w s p y z ∨ Below G w s p z y := by
  classical
  by_cases common : ∃ a, Below G w s p y a ∧ Below G w s p z a
  · obtain ⟨_,h,k⟩ := common
    exact h.compare k
  let B := branch G w s p
  have nd : (B y ++ B z).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨branch_nd,branch_nd,fun a ha b hb eq =>
      common ⟨b,member_branch.mp (eq ▸ ha),member_branch.mp hb⟩⟩
  have le : (B y ++ B z).length ≤ (B x).length := by
    apply nd.length_le_of_subset
    intro a ha
    apply member_branch.mpr
    rcases List.mem_append.mp ha with l|r
    · exact xy.trans (member_branch.mp l)
    · exact xz.trans (member_branch.mp r)
  rw [List.length_append] at le
  have ly := Nat.log2_self_le (Nat.ne_of_gt (List.length_pos_of_mem (member_branch.mpr yv)))
  have lz := Nat.log2_self_le (Nat.ne_of_gt (List.length_pos_of_mem (member_branch.mpr zt)))
  unfold tier at hy hz
  rw [hy] at ly
  rw [hz] at lz
  have lx := Nat.lt_log2_self (n := (B x).length)
  rw [Nat.pow_succ] at lx
  unfold B at *
  omega

theorem fork (pos : Positive G w) (sym : MetricSymm G w)
    (xy : Below G w s p x y) (yv : Below G w s p y v) (yt : Below G w s p y t)
    {a b} (vx : Best G w v x a) (xt : Best G w x t b) (vt : Best G w v t (a+b)) : x = y := by
  obtain ⟨i,j,sx,q,sy⟩ := xy
  obtain ⟨k,l,sy',r,sv⟩ := yv
  obtain ⟨m,o,sy'',u,st⟩ := yt
  rw [sy'.unique sy,assoc] at sv
  rw [sy''.unique sy,assoc] at st
  have q' := q.mono (G := G) (fun _ _ e => e.1)
  have r' := r.mono (G := G) (fun _ _ e => e.1)
  have u' := u.mono (G := G) (fun _ _ e => e.1)
  have eq := vx.unique (symmetric_best sym (sv.right sx.1 (q'.append r')))
  have eq' := xt.unique (st.right sx.1 (q'.append u'))
  have revR := symmetric_best sym (yvBest (sy := sy) (r := r') (sv := sv))
  have le := vt.2 (revR.1.append u')
  rw [eq,eq',← assoc,comm j l,assoc l,← assoc] at le
  have le' := (shift _ _ o).mp le
  have low := leftShift.mp (show l+(j+j) ≤ l+0 by rwa [add_zero,← assoc])
  exact walkZero pos q' (le_trans (grow (q'.ge pos)) low)
where
  yvBest {i j l : A} (sy : Best G w s y (i+j)) (r : Walk G w y v l)
      (sv : Best G w s v (i+(j+l))) : Best G w y v l := by
    rw [← assoc] at sv
    exact sv.right sy.1 r

theorem charge {R : Rel n} (pos : Positive G w) (sym : MetricSymm G w)
    (out : Out G (tree G p) w s) (back : InTree G R w t)
    (h : Hard G (tree G p) R w s t (.vertex x) v) :
    Rare G w s p x v ∨ Rare G w s p x t := by
  classical
  obtain ⟨rel,l,k,j,nt⟩ := h
  obtain ⟨_,_,sx,_,sv,_,xv⟩ := obstruct pos out.1 (fun h => out.2 h) j l (vertexMark x)
  obtain ⟨_,_,sx',_,st,_,xt⟩ := obstruct pos out.1 (fun h => out.2 h) rel.2 rel.1 (vertexMark x)
  obtain ⟨_,_,vx,xt',vt,_⟩ := obstruct pos back.1 (fun h => back.2 h) nt k (vertexMark x)
  have a : Below G w s p x v := ⟨_,_,sx,xv,sv⟩
  have b : Below G w s p x t := ⟨_,_,sx',xt,st⟩
  by_cases h : ∃ y, Below G w s p x y ∧ Below G w s p y v ∧
      tier G w s p y = tier G w s p x ∧ x ≠ y
  · obtain ⟨y,xy,yv,eq,ne⟩ := h
    refine .inr ⟨b,?_⟩
    intro z xz zt ez
    rcases branches_meet xy xz eq ez yv zt with yz|zy
    · exact False.elim (ne (fork pos sym xy yv (yz.trans zt) vx xt' vt))
    · exact fork pos sym xz (zy.trans yv) zt vx xt' vt
  · exact .inl ⟨a,fun y xy yv ey => Classical.byContradiction
      (fun ne => h ⟨y,xy,yv,ey,ne⟩)⟩
end SubsetFT
