import SubsetFT.Selected
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s t x y z : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p : Fin n → Fin n} {S : Hit.V n} {B : Edges n} {X : Rel n}

theorem successor (pos : Positive G w) (xz : Below G w s p x z) (ne : x ≠ z) :
    ∃ y, Next (Below G w s p) x y z := by
  let P := fun y a => Below G w s p x y ∧ x ≠ y ∧ Below G w s p y z ∧ Best G w s y a
  have ⟨_,_,_,_,m⟩ := xz
  obtain ⟨y,_,a,⟨xy,k,yz,h⟩,le⟩ := minimum (List.finRange n) P
    (fun _ _ a h => ⟨a,h,fun _ k => h.2.2.2.2 k.2.2.2.1⟩)
    ⟨z,List.mem_finRange _,_,xz,ne,selfEnd xz,m⟩
  refine ⟨y,xy,k,yz,?_⟩
  intro v xv vy
  by_cases eq : x = v
  · exact .inl eq.symm
  have ⟨b,c,g,r,l⟩ := vy
  have e := le v (List.mem_finRange _) b ⟨xv,eq,vy.trans yz,g⟩
  rw [h.unique l] at e
  exact .inr (walkZero pos (r.mono (fun _ _ a => a.1)) (leftShift.mp (by rwa [add_zero])))

def Bank (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (x z : Fin n) (q : Fin n → Fin n) (B : Edges n)
    (e f : Fin n × Fin n) : Rel n :=
  fun i j => (i,j) ∈ B ∨ (i,j) = e ∨ (i,j) = f ∨
    ∃ y, Next (Below G w s p) x y z ∧ Below G w s p x j ∧
      ¬Below G w s p y j ∧ j ≠ x ∧ q j = i ∧ G i j

theorem group19 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S) (x z : Fin n) :
    ∃ q, ∀ t l k, t ∈ S → Below G w s p x z → ¬LCA (Below G w s p) x t z →
      Pick G w s t k → Pick (cut G (.vertex x)) w s t l → k ≠ l →
      ∃ e f, ContainsOn (Bank G w s p x z q B e f) s l := by
  let active := ∃ t l k, t ∈ S ∧ Below G w s p x z ∧ ¬LCA (Below G w s p) x t z ∧
    Pick G w s t k ∧ Pick (cut G (.vertex x)) w s t l ∧ k ≠ l
  by_cases yes : active
  case neg => exact ⟨id,fun t l k a b c d e f => False.elim (yes ⟨t,l,k,a,b,c,d,e,f⟩)⟩
  obtain ⟨t,l,k,_,xz,no,o,m,d⟩ := yes
  have xt := Directed.belongs (dV := true) pos out (changed un out o m d)
  have ne : x ≠ z := by
    intro eq
    subst z
    exact no ⟨xt,xz,fun _ _ h => h⟩
  have ns : s ≠ x := by
    intro eq
    have ⟨_,_,r⟩ := m
    have j := r.1.flip
    cases j with
    | nil =>
      apply no
      exact ⟨xt,xz,fun _ a _ => eq ▸ a⟩
    | step _ e => exact e.2.1 eq
  obtain ⟨y,nx⟩ := successor pos xz ne
  let O := fun i => Below G w s p x i ∧ ¬Below G w s p y i ∧ i ≠ x
  obtain ⟨W,q,_,_,aux⟩ := auxiliary19 (O := O) pos un out xt (fun _ h => ⟨h.1,h.2.2⟩) ns
  refine ⟨q,?_⟩
  intro t l k ht _ no orig now diff
  obtain ⟨R,back,cr⟩ := base.2 t ht
  have yt := observation17 pos un out orig now diff nx no
  obtain ⟨u,v,a,b,c,nu,_,left,bu,span,right,_,best⟩ :=
    lemma18 pos sym out back nx.1 nx.2.1 yt now
  let C := cut G (.vertex x)
  suffices ∃ e f, Walk (fun i j => C i j ∧ Bank G w s p x z q B e f i j) w u v b by
    obtain ⟨e,f,mid⟩ := this
    let H : Rel n := fun i j => C i j ∧ Bank G w s p x z q B e f i j
    have full : Walk H w s t (a+b+c) := ((left.mono (G := H) (fun _ _ h =>
      ⟨⟨out.1 h.1,h.2⟩,.inl (base.1 _ _ h.1)⟩)).append mid).append
      (right.mono (fun _ _ h => ⟨⟨back.1 h.1,h.2⟩,.inl (cr _ _ h.1)⟩))
    obtain ⟨_,r,_⟩ := force un (cutSub _ _) (J := H) (fun _ _ h => h.1) now
      (by rintro _ ⟨_,r,j⟩; exact ⟨_,full,le_trans (best.2 r) j⟩)
    exact ⟨e,f,fun _ _ h => (arcIn r h).2⟩
  rcases span with ⟨e,rfl⟩|⟨i,j,b,e,oi,r,_,f,rfl⟩
  · exact ⟨(u,v),(u,v),singleArc ⟨e,.inr (.inl rfl)⟩⟩
  let H : Rel n := fun a b => C a b ∧ Bank G w s p x z q B (u,i) (j,v) a b
  have pref : Walk C w s j (a+w u i+b) :=
    (Walk.step (left.mono (G := C) (fun _ _ h => ⟨out.1 h.1,h.2⟩)) e).append (r.mono (fun _ _ h => h.1))
  have opt : Best C w s j (a+w u i+b) := by
    have g : Best C w s t (a+w u i+b+(w j v+c)) := by simpa only [assoc] using best
    exact g.left pref ((singleArc f).append (right.mono (fun _ _ h => ⟨back.1 h.1,h.2⟩)))
  obtain ⟨m,rm⟩ := walk_to_list r
  have gg := changeGraph (H := inside G O) (fun _ _ h => ⟨h.1.1,h.2⟩) rm
  have sel := aux u i j a b m nu bu e.1 oi gg opt
  have m' : Walk H w i j b := by
    apply list_to_walk (l := m)
    apply routeOn rm
    intro i j h
    obtain ⟨a,k⟩ := sel i j h
    obtain ⟨c,_,b,d,g⟩ := arcIn rm h
    exact ⟨c,.inr (.inr (.inr ⟨y,nx,b,d,g,a.2,k⟩))⟩
  have h : H u i := ⟨e,.inr (.inl rfl)⟩
  exact ⟨(u,i),(j,v),.step ((singleArc h).append m') ⟨f,.inr (.inr (.inl rfl))⟩⟩
end SubsetFT.Select

namespace SubsetFT.Select
variable {n : Nat} {s : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p lastQ : Fin n → Fin n} {S : Hit.V n} {B : Edges n}

def Covered (B : Edges n) (s : Fin n) (C : List (Index n)) (H : Rel n) :=
  ∀ i, i ∈ C → ContainsOn (fun u v => (u,v) ∈ B ∨ H u v) s i.2.2

theorem combine (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S)
    (X : Rel n) (C : List (Index n))
    (valid : ∀ i, i ∈ C → Record G w s p S X i.1 i.2.1 i.2.2) :
    ∃ q e f, Covered B s C (Haux G w s p X q C e f) := by
  classical
  let q := fun x z => Classical.choose (group19 pos sym un out base x z)
  have each : ∀ i : Index n, ∃ pair : (Fin n × Fin n) × (Fin n × Fin n), i ∈ C →
      ∃ x, X x i.2.1 ∧ ContainsOn (Bank G w s p x i.2.1 (q x i.2.1) B pair.1 pair.2) s i.2.2 := by
    intro i
    by_cases h : i ∈ C
    · obtain ⟨a,x,k,g,b,c,d,m,l⟩ := valid i h
      obtain ⟨e,f,r⟩ := Classical.choose_spec (group19 pos sym un out base x i.2.1)
        _ _ _ a b c d m l
      exact ⟨(e,f),fun _ => ⟨x,g,r⟩⟩
    exact ⟨((s,s),(s,s)),fun m => False.elim (h m)⟩
  refine ⟨q,fun i => (Classical.choose (each i)).1,fun i => (Classical.choose (each i)).2,?_⟩
  intro i hi u v a
  obtain ⟨x,h,r⟩ := Classical.choose_spec (each i) hi
  rcases r u v a with b|e|f|⟨y,g⟩
  · exact .inl b
  · exact .inr (.inr ⟨i,hi,.inl e⟩)
  · exact .inr (.inr ⟨i,hi,.inr f⟩)
  exact .inr (.inl ⟨x,y,_,h,g⟩)

theorem lemma19 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S)
    (r z : Fin n) (C : List (Index n))
    (valid : ∀ i, i ∈ C → Record G w s p S (fun x j => Below G w s p r x ∧ j = z) i.1 i.2.1 i.2.2) :
    ∃ H, Covered B s C H ∧ AtMost true H ((branch G w s p r).length + 2*C.length) := by
  obtain ⟨q,e,f,h⟩ := combine pos sym un out base _ C valid
  exact ⟨_,h,count19 pos s p r z q C e f⟩

theorem lemma21 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S) (nd : S.Nodup)
    (hp : Intersections (Below G w s p) lastQ) (C : List (Index n)) (nc : C.Nodup)
    (ok : ∀ i, i ∈ C → Record G w s p S (fun x j => lastQ x = j) i.1 i.2.1 i.2.2 ∧
      i.2.2.length ≤ n/S.length) :
    ∃ H, Covered B s C H ∧ AtMost true H (7*n*height n) := by
  obtain ⟨q,e,f,h⟩ := combine pos sym un out base (fun x j => lastQ x = j) C (fun i a => (ok i a).1)
  exact ⟨_,h,count21 pos un out hp S nd q C nc ok e f⟩
end SubsetFT.Select
