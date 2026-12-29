import SubsetFT.Repair
namespace SubsetFT
open Std Scale

variable {n : Nat} {s t x y v : Fin n} {f g : Fault n}
def Marker (f : Fault n) (x : Fin n) := ∀ u v, ¬ live f u v → u = x ∨ v = x
theorem vertexMark (x : Fin n) : Marker (.vertex x) x := by
  intro a b h; simp [live] at h; grind
theorem edgeMarks (x y : Fin n) : Marker (.edge x y) x ∧ Marker (.edge x y) y := by
  constructor <;> intro a b h <;> simp [live] at h <;> simp [h]
theorem pairMarks (x y : Fin n) : Marker (.pair x y) x ∧ Marker (.pair x y) y := by
  constructor <;> intro a b h <;> simp only [live] at h <;>
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp_all <;> grind

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G T R : Rel n} {w : Cost n A} {a b : A}
theorem obstruct (pos : Positive G w) (sub : Sub T G)
    (treeBest : ∀ {c}, Best G w s t c → Walk T w s t c)
    (no : ¬Via G T w s t f) (reach : ∃ d, Walk (cut G f) w s t d) (mark : Marker f x) :
    ∃ a b, Best G w s x a ∧ Best G w x t b ∧ Best G w s t (a+b) ∧
      Walk T w s x a ∧ Walk T w x t b := by
  obtain ⟨_,p⟩ := reach
  obtain ⟨c,h⟩ := shortest pos (p.mono (cutSub _ _))
  obtain ⟨a,b,l,r,u,v,eq⟩ := split_best sub h (treeBest h) (H := cut T f)
    (fun i j e k => mark i j (fun live' => k ⟨e,live'⟩)) (fun z => no ⟨_,h,z⟩)
  exact ⟨_,_,l,r,eq ▸ h,u,v⟩

omit [Scale A] [LE A] in
theorem increasing (ord : Forward G) (p : Walk G w s t a) : s.val ≤ t.val := by
  induction p with
  | nil => exact Nat.le_refl _
  | step _ e ih => have := ord e; omega

theorem dagMark (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ord : Forward G) (h : Hard G T R w s t f v) (m : Marker f x) : x = v := by
  obtain ⟨_,r,q,j,k⟩ := h
  obtain ⟨_,_,_,l,_⟩ := obstruct pos out.1 (fun h => out.2 h) j r m
  obtain ⟨_,_,u,_⟩ := obstruct pos back.1 (fun h => back.2 h) k q m
  exact Fin.ext (Nat.le_antisymm (increasing ord l.1) (increasing ord u.1))

theorem walkZero (pos : Positive G w) (p : Walk G w s t a) (h : a ≤ 0) : s = t := by
  cases p with
  | nil => rfl
  | step q e =>
    have b := q.ge pos
    rw [comm] at h
    exact False.elim (pos e (le_trans (grow b) h))

theorem cancel {a b d : A} (h : a+d = b+d) : a = b :=
  le_antisymm ((shift a b d).mp (by rw [h]; exact le_refl _)) ((shift b a d).mp (by rw [h]; exact le_refl _))

theorem doubleMono {a b : A} (h : a+a ≤ b+b) : a ≤ b := by
  rcases (le_total : a ≤ b ∨ b ≤ a) with k|k
  · exact k
  · exact (shift _ _ a).mp (le_trans h (leftShift.mpr k))

def MetricSymm (G : Rel n) (w : Cost n A) := Symm G ∧ ∀ a b, w a b = w b a

theorem symmetric_best (sym : MetricSymm G w) (h : Best G w s t a) : Best G w t s a := by
  have eqG : rev G = G := funext fun u => funext fun v => propext ⟨fun e => sym.1 e,fun e => sym.1 e⟩
  have eqw : rev w = w := funext fun u => funext fun v => sym.2 v u
  simpa only [eqG,eqw] using h.flip

/-- If a fault obstructs both sides of v and the original s-t route, every
marker x satisfies d(s,v)+d(s,t) = 2 d(s,x)+d(v,t). -/
theorem projection (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (sym : MetricSymm G w) (h : Hard G T R w s t f v) (m : Marker f x)
    (sx : Best G w s x a) {p q r : A} (sv : Best G w s v p) (vt : Best G w v t q)
    (st : Best G w s t r) : p+r = a+a+q := by
  obtain ⟨rel,l,k,j,z⟩ := h
  obtain ⟨b,c,sx',xt,st',_⟩ := obstruct pos out.1 (fun h => out.2 h) rel.2 rel.1 m
  obtain ⟨d,e,sx'',xv,sv',_⟩ := obstruct pos out.1 (fun h => out.2 h) j l m
  obtain ⟨g,i,vx,xt',vt',_⟩ := obstruct pos back.1 (fun h => back.2 h) z k m
  rw [sv.unique sv',st.unique st',vt.unique vt',sx''.unique sx,sx'.unique sx,
    vx.unique (symmetric_best sym xv),xt'.unique xt]
  rw [← assoc,assoc a e,comm e a,← assoc,assoc]

theorem sameMarker (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (sym : MetricSymm G w) (h : Hard G T R w s t f v) (k : Hard G T R w s t g v)
    (mx : Marker f x) (my : Marker g y) : x = y := by
  obtain ⟨a,b,sx,xt,st,l,r⟩ := obstruct pos out.1 (fun h => out.2 h) h.1.2 h.1.1 mx
  obtain ⟨c,_,sy,_⟩ := obstruct pos out.1 (fun h => out.2 h) k.1.2 k.1.1 my
  obtain ⟨_,_,_,_,sv,_⟩ := obstruct pos out.1 (fun h => out.2 h) h.2.2.2.1 h.2.1 mx
  obtain ⟨_,_,_,_,vt,_⟩ := obstruct pos back.1 (fun h => back.2 h) h.2.2.2.2 h.2.2.1 mx
  have eq := cancel ((projection pos out back sym h mx sx sv vt st).symm.trans
    (projection pos out back sym k my sy sv vt st))
  have ac := le_antisymm (doubleMono (a := a) (b := c) (eq ▸ le_refl _))
    (doubleMono (a := c) (b := a) (eq ▸ le_refl _))
  subst c
  have safe : ∀ i j, T i j → ¬ cut T g i j → i = y ∨ j = y :=
    fun i j e bad => my i j (fun live' => bad ⟨e,live'⟩)
  by_cases left : Walk (cut T g) w s x a
  · have bad : ¬Walk (cut T g) w x t b := fun right => k.1.2 ⟨_,st,left.append right⟩
    obtain ⟨d,e,xy,yt,_,_,be⟩ := split_best out.1 xt r safe bad
    have pre : Best G w s y (a+d) := by
      rw [be,← assoc] at st
      have post : Walk G w y t e := yt.1
      exact st.left (sx.1.append xy.1) post
    have eq' := pre.unique sy
    exact walkZero pos xy.1 (leftShift.mp (show a+d ≤ a+0 by rw [eq',add_zero]; exact le_refl _))
  · obtain ⟨d,e,sy',yx,_,_,ae⟩ := split_best out.1 sx l safe left
    rw [sy'.unique sy] at ae
    exact (walkZero pos yx.1 (leftShift.mp (show a+e ≤ a+0 by rw [add_zero,← ae]; exact le_refl _))).symm
end SubsetFT
