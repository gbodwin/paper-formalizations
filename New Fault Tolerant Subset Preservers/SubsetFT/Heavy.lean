import SubsetFT.Incidence
namespace SubsetFT.Select
open Review Directed Std Scale
variable {n : Nat} {s t x v z : Fin n} {G R : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p lastQ : Fin n → Fin n} {S : Hit.V n} {B : Edges n}

theorem pivotal (pos : Positive G w) (sym : MetricSymm G w)
    (out : Out G (tree G p) w s) (back : InTree G R w t)
    (xz : Below G w s p x z) (no : ¬ LCA (Below G w s p) x t z)
    (h : Hard G (tree G p) R w s t (.vertex x) v) :
    LCA (Below G w s p) x v z := by
  obtain ⟨rel,l,k,j,nt⟩ := h
  obtain ⟨_,_,sx,_,sv,_,xv⟩ := obstruct pos out.1 (fun h => out.2 h) j l (vertexMark x)
  obtain ⟨_,_,vx,xt,vt,_⟩ := obstruct pos back.1 (fun h => back.2 h) nt k (vertexMark x)
  have a : Below G w s p x v := ⟨_,_,sx,xv,sv⟩
  have b := belongs (dV := true) pos out rel
  refine ⟨a,xz,?_⟩
  intro u uv uz
  apply Classical.byContradiction
  intro ux
  have xu := (a.compare uv).resolve_right ux
  apply no
  refine ⟨b,xz,?_⟩
  intro y yt yz
  rcases xz.compare yz with xy|yx
  · rcases uz.compare yz with uy|yu
    · have eq := fork pos sym xu uv (uy.trans yt) vx xt vt
      exact False.elim (ux (eq ▸ xu.self))
    have eq := fork pos sym xy (yu.trans uv) yt vx xt vt
    exact eq ▸ xy.self
  exact yx

def Trees (G : Rel n) (w : Cost n A) (p : Fin n → Fin n) (B : Edges n) (S : Hit.V n) :=
  (∀ i j, tree G p i j → (i,j) ∈ B) ∧
    ∀ t, t ∈ S → ∃ R, InTree G R w t ∧ ∀ i j, R i j → (i,j) ∈ B

def Record (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n) (S : Hit.V n)
    (X : Fin n → Fin n → Prop) (t z : Fin n) (l : Hit.V n) :=
  t ∈ S ∧ ∃ x k, X x z ∧ Below G w s p x z ∧ ¬LCA (Below G w s p) x t z ∧
    Pick G w s t k ∧ Pick (cut G (.vertex x)) w s t l ∧ k ≠ l

def Contains (B : Edges n) (s : Fin n) (l : Hit.V n) :=
  ∀ u v, Arc s l u v → (u,v) ∈ B

theorem chargeRecords (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S)
    (X : Fin n → Fin n → Prop) (D : Edges n)
    (bill : ∀ x z, X x z → ∀ v, Below G w s p x v → (v,z) ∈ D)
    (C : List (Fin n × Fin n × Hit.V n)) :
    ∃ H : Edges n, H.length ≤ D.length+C.length ∧
      ∀ t z l, (t,z,l) ∈ C → Record G w s p S X t z l → Contains (H ++ B) s l := by
  obtain ⟨E,len,patch⟩ := parents pos s p D
  let F := fun (i : Fin n × Fin n × Hit.V n) (M : Edges n) =>
    Record G w s p S X i.1 i.2.1 i.2.2 → Contains (M ++ (E ++ B)) s i.2.2
  have each : ∀ i, ∃ M, M.length ≤ 1 ∧ F i M := by
    rintro ⟨t,z,l⟩
    by_cases recd : Record G w s p S X t z l
    · obtain ⟨ht,x,k,a,b,no,orig,now,ne⟩ := recd
      obtain ⟨R,back,cr⟩ := base.2 t ht
      obtain ⟨q,hq,store⟩ := patch x
      have ch : ∀ v, Hard G (tree G p) R w s t (.vertex x) v → (q v,v) ∈ E ++ B := by
        intro v h
        have r := pivotal pos sym out back b no h
        exact List.mem_append_left _ (store v z (bill _ _ a v r.1) r)
      obtain ⟨e,h⟩ := repair out back pos (fun _ _ j => List.mem_append_right _ (base.1 _ _ j))
        (fun _ _ j => List.mem_append_right _ (cr _ _ j)) (changed un out orig now ne) ch hq
      have sm : Sub (cut (keep G (e::(E ++ B))) (.vertex x)) (cut G (.vertex x)) :=
        fun _ _ j => ⟨j.1.1,j.2⟩
      obtain ⟨_,r,_⟩ := force un (cutSub _ _) sm now h
      exact ⟨[e],by simp,fun _ _ _ j => (arcIn r j).1.2⟩
    exact ⟨[],by simp,fun h => False.elim (recd h)⟩
  obtain ⟨M,k,r⟩ := bundle C F _ each
  refine ⟨M ++ E,by rw [List.length_append,len];omega,?_⟩
  intro t z l m h u v a
  obtain ⟨U,sub,g⟩ := r _ m
  rw [List.append_assoc]
  exact (List.mem_append.mp (g h u v a)).elim (fun i => List.mem_append_left _ (sub i))
    (fun i => List.mem_append_right _ i)

theorem local19 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S)
    (y z : Fin n) (C : List (Fin n × Fin n × Hit.V n)) :
    ∃ H : Edges n, H.length ≤ (branch G w s p y).length+C.length ∧
      ∀ t l, (t,z,l) ∈ C → Record G w s p S (fun x _ => Below G w s p y x) t z l →
        Contains (H ++ B) s l := by
  obtain ⟨H,k,r⟩ := chargeRecords pos sym un out base
    (fun x j => Below G w s p y x ∧ j = z) ((branch G w s p y).map (fun i => (i,z)))
    (by rintro x _ ⟨yx,rfl⟩ v xv; exact List.mem_map.mpr ⟨v,member_branch.mpr (yx.trans xv),rfl⟩) C
  refine ⟨H,by simpa using k,?_⟩
  rintro t l m ⟨a,x,k,yx,h⟩
  exact r _ _ _ m ⟨a,x,k,⟨yx,rfl⟩,h⟩

theorem source21 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S) (nd : S.Nodup)
    (hp : Intersections (Below G w s p) lastQ) :
    ∃ H : Edges n, H.length ≤ 4*n*height n ∧
      ∀ t z l, Record G w s p S (fun x j => lastQ x = j) t z l →
        l.length ≤ n/S.length → Contains (H ++ B) s l := by
  obtain ⟨D,d,bill⟩ := incidence hp
  obtain ⟨C,c,count⟩ := perSource pos un out hp S (n/S.length)
  obtain ⟨H,k,r⟩ := chargeRecords pos sym un out base (fun x j => lastQ x = j)
    D (by rintro x _ rfl; exact bill x) C
  refine ⟨H,?_,?_⟩
  · have sl := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at sl
    have a := Nat.mul_div_le n S.length
    have b : S.length*(n/S.length+2) ≤ 3*n := by rw [Nat.mul_add];omega
    rw [Nat.mul_comm (height n),← Nat.mul_assoc] at c
    have h := Nat.mul_le_mul_right (height n) b
    rw [Nat.mul_assoc 3] at h
    rw [Nat.mul_assoc 4]
    omega
  intro t z l m le
  have ⟨a,x,k,eq,_,_,o,q,ne⟩ := m
  apply r t z l _ m
  rw [← eq]
  exact count t a x l k o q ne le
end SubsetFT.Select
