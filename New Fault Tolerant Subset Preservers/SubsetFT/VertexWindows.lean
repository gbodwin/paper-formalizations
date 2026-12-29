import SubsetFT.Exhaustive
namespace SubsetFT.Reduction
open Std Scale Select Review
open Windows (left right)
variable {n k : Nat} {s t u : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {S : Hit.V n} {f : Fault n}

def remove (H : Rel n) (e : Fin n × Fin n) := cut H (.pair e.1 e.2)
def Needed (G H : Rel n) (w : Cost n A) (S : Hit.V n) (e : Fin n × Fin n) :=
  ¬Preserves G (remove H e) w (productPairs S S) (single false true)

def Minimal (G H : Rel n) (w : Cost n A) (S : Hit.V n) (D : Edges n) :=
  Symm H ∧ Preserves G H w (productPairs S S) (single false true) ∧
    D.Nodup ∧ Covers false H D ∧ ∀ e, e ∈ D → Needed G H w S e

omit [Scale A] in
theorem minimal (G : Rel n) (sym : Symm G) (w : Cost n A) (S : Hit.V n) :
    ∃ H D, Minimal G H w S D := by
  let full := cross (List.finRange n) (List.finRange n)
  have nd : full.Nodup := by
    unfold full cross List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_finRange _)
      exact fun h e => h (congrArg Prod.snd e)
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro a b h e he f hf eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
      exact h (congrArg Prod.fst eq)
  suffices ∀ m, ∀ (H : Rel n) (D : Edges n), D.length = m → D.Nodup → Symm H →
      Covers false H D → Preserves G H w (productPairs S S) (single false true) →
      ∃ J L, Minimal G J w S L from
    this _ G full rfl nd sym (fun _ _ _ => .inl (cross_mem.mpr
      ⟨List.mem_finRange _,List.mem_finRange _⟩)) ⟨fun _ _ h => h,fun _ _ _ _ _ _ => Iff.rfl⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H D len nd sym cov pr
    by_cases drop : ∃ e, e ∈ D ∧ Preserves G (remove H e) w (productPairs S S) (single false true)
    · obtain ⟨e,he,p⟩ := drop
      have lt : (D.erase e).length < m := by
        have := List.length_pos_of_mem he
        rw [List.length_erase_of_mem he]; omega
      apply ih _ lt _ _ rfl (nd.erase e) _ _ p
      · exact fun _ _ h => ⟨sym h.1,fun eq => h.2.2 ⟨eq.2,eq.1⟩,fun eq => h.2.1 ⟨eq.2,eq.1⟩⟩
      · intro x y h
        rcases cov h.1 with d|⟨_,d⟩
        · exact .inl ((List.mem_erase_of_ne (fun eq => h.2.1
            ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)).mpr d)
        · exact .inr ⟨rfl,(List.mem_erase_of_ne (fun eq => h.2.2
            ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩)).mpr d⟩
    · exact ⟨H,D,sym,pr,nd,cov,fun e h p => drop ⟨e,h,p⟩⟩

theorem forcing {e : Fin n × Fin n} (pos : Positive H w)
    (pr : Preserves G H w (productPairs S S) (single false true)) (h : Needed G H w S e) :
    ∃ f s t a, single false true f ∧ s ∈ S ∧ t ∈ S ∧ Best (cut H f) w s t a ∧
      ¬Within (cut (remove H e) f) w s t a := by
  apply Classical.byContradiction
  intro bad
  apply h
  apply preserves_of_route (fun _ _ edge => pr.1 edge.1)
  intro f hf s t pair b wb
  obtain ⟨_,p,le⟩ := (pr.2 f hf s t pair b).mp wb
  obtain ⟨a,ha⟩ := shortest (fun _ _ edge => pos edge.1) p
  have r : Within (cut (remove H e) f) w s t a := Classical.byContradiction
    (fun no => bad ⟨f,s,t,a,hf,pair.1,pair.2,ha,no⟩)
  obtain ⟨_,q,l⟩ := r
  exact ⟨_,q,le_trans l (le_trans (ha.2 p) le)⟩

def ShortStore (H : Rel n) (w : Cost n A) (U : Hit.V n) (k : Nat) (D : Edges n) :=
  ∀ s t, s ∈ U → t ∈ U → ∀ f, single false true f →
    ∀ l, Pick (cut H f) w s t l → l.length ≤ k+k →
      ∀ i j, Arc s l i j → (i,j) ∈ D ∨ (j,i) ∈ D

omit [Scale A] [LE A] in
theorem hops {l : Hit.V n} {a : Refined A} (p : route G (refineCost w) t s l a) :
    l.length = a.hops := by
  induction l generalizing s a with
  | nil =>
    rw [route] at p
    rw [p.2]
    rfl
  | cons y l ih =>
    rw [route] at p
    obtain ⟨_,b,r,rfl⟩ := p
    rw [List.length_cons,ih r]
    exact Nat.add_comm _ 1

theorem pinch {e : Fin n × Fin n} {a b c : Refined A} {x y : Fin n}
    (hf : single false true f) (best : Best (cut H f) (refineCost w) s t (a+b+c))
    (bad : ¬Within (cut (remove H e) f) (refineCost w) s t (a+b+c))
    (l : Walk (cut (remove H e) f) (refineCost w) s x a)
    (m : Walk (cut H f) (refineCost w) x y b)
    (r : Walk (cut (remove H e) f) (refineCost w) y t c)
    (len : b.hops ≤ k+k) {U : Hit.V n} {D : Edges n}
    (hx : x ∈ U) (hy : y ∈ U) (store : ShortStore H (refineCost w) U k D) :
    e ∈ D ++ D.map Prod.swap := by
  have sub : Sub (cut (remove H e) f) (cut H f) := fun _ _ j => ⟨j.1.1,j.2⟩
  have opt := (best.left ((l.mono sub).append m) (r.mono sub)).right (l.mono sub) m
  obtain ⟨path,q⟩ := walk_to_list m
  have cs := store x y hx hy f hf path ⟨_,q,opt⟩ (by rw [hops q];exact len)
  apply Classical.byContradiction
  intro no
  have z : Walk (cut (remove H e) f) (refineCost w) x y b := by
    apply list_to_walk (l := path)
    apply routeOn q
    intro i j edge
    have h := arcIn q edge
    have miss : (i,j) ≠ e ∧ (j,i) ≠ e := by
      rcases cs _ _ edge with g|g
      · exact ⟨fun eq => no (List.mem_append_left _ (eq ▸ g)),fun eq =>
          no (List.mem_append_right _ (List.mem_map.mpr ⟨_,g,eq⟩))⟩
      exact ⟨fun eq => no (List.mem_append_right _ (List.mem_map.mpr ⟨_,g,eq⟩)),
        fun eq => no (List.mem_append_left _ (eq ▸ g))⟩
    exact ⟨⟨h.1,fun v => miss.1 (Prod.ext v.1 v.2),fun v => miss.2 (Prod.ext v.2 v.1)⟩,h.2⟩
  exact bad ⟨_,(l.append z).append r,le_refl _⟩

def Capture (H : Rel n) (w : Cost n A) (S : Hit.V n) (k : Nat)
    (e : Fin n × Fin n) (X Y : Hit.V n) :=
  X.Nodup ∧ k ≤ X.length ∧ Y.Nodup ∧ k ≤ Y.length ∧
  ∀ U D, S ⊆ U → (∃ x, x ∈ U ∧ x ∈ X) → (∃ y, y ∈ U ∧ y ∈ Y) →
    ShortStore H w U k D → e ∈ D ++ D.map Prod.swap

theorem capture {e : Fin n × Fin n} (pos : Positive H (refineCost w))
    (pr : Preserves G H (refineCost w) (productPairs S S) (single false true))
    (h : Needed G H (refineCost w) S e) (lim : k ≤ n) :
    ∃ X Y, Capture H (refineCost w) S k e X Y := by
  obtain ⟨f,s,t,a,hf,hs,ht,best,bad⟩ := forcing pos pr h
  have lost : ∀ i j, cut H f i j → ¬cut (remove H e) f i j → i = e.1 ∨ j = e.1 :=
    fun i j edge no => (pairMarks e.1 e.2).1 i j (fun pass => no ⟨⟨edge.1,pass⟩,edge.2⟩)
  obtain ⟨l,r,p,q,rfl⟩ := split_walk best.1 lost (fun z => bad ⟨_,z,le_refl _⟩)
  obtain ⟨X,nx,lx,px⟩ := left lost (best.left p q) lim
  obtain ⟨Y,ny,ly,py⟩ := right lost (best.right p q) lim
  refine ⟨X,Y,nx,lx,ny,ly,?_⟩
  rintro U D sub ⟨x,hx,xx⟩ ⟨y,hy,yy⟩ store
  obtain ⟨i,b,c,hi,l',m,el,hc⟩ := px x xx
  obtain ⟨j,d,g,hj,m',r',er,hd⟩ := py y yy
  have iu : i ∈ U := hi.elim (fun e => e.symm ▸ sub hs) (fun e => e.symm ▸ hx)
  have ju : j ∈ U := hj.elim (fun e => e.symm ▸ sub ht) (fun e => e.symm ▸ hy)
  rw [el,er,← assoc,assoc b c d] at best bad
  exact pinch hf best bad l' (m.append m') r' (Nat.add_le_add hc hd) iu ju store
end SubsetFT.Reduction
