import Layer
namespace Layer
open MLWAS Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

def lanes (l : ℕ) : J l ↪ B l × B l :=
  (Function.Embedding.nonempty_of_card_le (by
    simp only [J,B,X,T,P,Fintype.card_prod,Fintype.card_fin]
    ring_nf; exact Nat.mul_le_mul_left _ (by decide))).some

def side (j : J l) (r : ℕ) : B l :=
  if r % 2 = 0 then (lanes l j).1 else (lanes l j).2

def slot (j : J l) : T l := ⟨j.2.2.val,by
  have h := j.2.2.isLt
  have : 0 < l := by omega
  have := Nat.pow_le_pow_right this (by decide : 1 ≤ 3)
  rw [pow_one] at this
  omega⟩

def finish (j : J l) := dst (j.2.1,slot j)
def entry (j : J l) := port j.2.1 (slot j)
def time (j : J l) := l+j.2.2.val

def point (j : J l) (r : ℕ) :=
  if h : r < l then row ⟨r,h⟩ (side j r) else finish j

def arc (j : J l) (r : ℕ) := s(point j r,point j (r+1))
def first (j : J l) := s(src j.1,entry j)
def second (j : J l) := s(entry j,point j 0)
def path (j : J l) := insert (first j) (insert (second j) ((range l).image (arc j)))

theorem entry_level (j : J l) : level (entry j) = time j := by
  change l+j.2.2.val%l = _
  rw [Nat.mod_eq_of_lt j.2.2.isLt]; rfl

theorem point_level (j : J l) (r : ℕ) (hr : r ≤ l) : level (point j r) = 3*l+r := by
  unfold point
  split
  · rfl
  next h =>
    change 4*l = _
    omega

theorem positions (j : J l) {r : ℕ} (h : r < l) :
    arc j r ∈ (graph l).E ∧ (graph l).w (arc j r) = 1 := by
  have a := point_level j r h.le
  have b := point_level j (r+1) h
  have ne : point j r ≠ point j (r+1) := by intro eq; rw [eq] at a; omega
  have w : (graph l).w (arc j r) = 1 := by
    rw [arc,valueW,thick,a,b,gap]
    split <;> omega
  exact ⟨has ne w.ge (w.le.trans (by omega)),w⟩

theorem front (j : J l) :
    first j ∈ (graph l).E ∧ (graph l).w (first j) = time j ∧
    second j ∈ (graph l).E ∧ (graph l).w (second j) = 3*l-time j := by
  have c : level (src j.1) = 0 := rfl
  have a := entry_level j
  have b := point_level j 0 (Nat.zero_le _)
  have t : l ≤ time j ∧ time j < 2*l := by unfold time; omega
  have p : (graph l).w (first j) = time j := by
    rw [first,valueW,thick,a,c,gap]; split <;> omega
  have q : (graph l).w (second j) = 3*l-time j := by
    rw [second,valueW,thick,a,b,gap]; split <;> omega
  have ne : src j.1 ≠ entry j := by intro e; rw [e] at c; omega
  have nf : entry j ≠ point j 0 := by intro e; rw [e] at a; omega
  exact ⟨has ne ((show 1 ≤ time j by omega).trans p.ge) (p.le.trans (by omega)),p,
    has nf ((show 1 ≤ 3*l-time j by omega).trans q.ge) (q.le.trans (by omega)),q⟩

theorem tail_trace (j : J l) (r n : ℕ) (eq : r+n=l) :
    Trace (graph l) (point j r) (finish j) n ((Ico r l).image (arc j)) := by
  induction n generalizing r with
  | zero =>
    have e : r = l := by omega
    subst r
    simp [point]
    exact .nil _
  | succ n ih =>
    have h := Trace.cons (a := point j r) (ih (r+1) (by omega))
    have e : Ico r l = insert r (Ico (r+1) l) := by
      ext x; simp; omega
    rw [e,image_insert]
    change Trace _ _ _ ((graph l).w (arc j r)+n) (insert (arc j r) _) at h
    rw [(positions j (by omega : r < l)).2,Nat.add_comm] at h
    exact h

theorem spec (j : J l) :
    path j ⊆ (graph l).E ∧
    Trace (graph l) (src j.1) (finish j) (4*l) (path j) ∧
    Short (graph l) (src j.1) (finish j) (4*l) ∧
    Walk (graph l) (path j) (entry j) (finish j) (4*l-time j) := by
  obtain ⟨a,b,c,d⟩ := front j
  have t : time j < 2*l := by unfold time; omega
  have e : Ico 0 l = range l := by ext; simp
  have r := tail_trace j 0 l (by omega)
  rw [e] at r
  have u := Trace.cons (a := entry j) r
  change Trace _ _ _ ((graph l).w (second j)+l) _ at u
  rw [d,show 3*l-time j+l=4*l-time j by omega] at u
  refine ⟨insert_subset a (insert_subset c ?_),?_,?_,?_⟩
  · intro e m
    obtain ⟨r,h,rfl⟩ := mem_image.mp m
    exact (positions j (mem_range.mp h)).1
  · have v := Trace.cons (a := src j.1) u
    change Trace _ _ _ ((graph l).w (first j)+(4*l-time j)) _ at v
    rw [b,Nat.add_sub_of_le (by omega)] at v
    exact v
  · intro d w
    have h := lipschitz w
    change 4*l ≤ 0+d at h
    omega
  · exact u.walk.mono (subset_insert ..)

theorem no_cross (j : J l) (x : X l) (p : P l) (a : T l)
    (m : s(src x,port p a) ∈ path j) : x = j.1 ∧ p = j.2.1 ∧ a = slot j := by
  rcases mem_insert.mp m with e|m
  · simp [first,src,entry,port] at e
    exact ⟨Prod.ext e.1.1 e.1.2,e.2⟩
  rcases mem_insert.mp m with e|m
  · have f := Sym2.eq_iff.mp e
    have h := point_level j 0 (Nat.zero_le _)
    have c : level (src x) = 0 := rfl
    rcases f with ⟨eq,_⟩|⟨eq,_⟩
    · simp [src,entry,port] at eq
    rw [← eq] at h
    have := j.2.2.isLt
    omega
  obtain ⟨r,h,e⟩ := mem_image.mp m
  have a := point_level j r (mem_range.mp h).le
  have b := point_level j _ (mem_range.mp h)
  have c : level (src x) = 0 := rfl
  rcases Sym2.eq_iff.mp e with ⟨eq,_⟩|⟨_,eq⟩
  · rw [eq] at a; have := j.2.2.isLt; omega
  rw [eq] at b; have := j.2.2.isLt; omega

end
end Layer

