import EpicFail.LegCount
import EpicFail.Bridge
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} {x y z u v : V} {l t a b : List V} {e : Sym2 V}

/-- Vertex list specified by a marked oriented edge and two legs. -/
def spine (u v : V) (l t : List V) := l.reverse ++ u::v::t

theorem unwind (u : V) (l t : List V) :
    ∃ p, l.reverse ++ u::t = l.getLastD u :: p ∧
      edges (l.getLastD u) p = (edges u l).reverse ++ edges u t ∧
      p.getLastD (l.getLastD u) = t.getLastD u := by
  induction l generalizing u t with
  | nil => exact ⟨t,rfl,rfl,rfl⟩
  | cons w l ih =>
    obtain ⟨p,hp,he,hf⟩ := ih w (u::t)
    refine ⟨p,?_,?_,?_⟩
    · rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.getLastD_cons,hp]
    · rw [List.getLastD_cons,he,edges,edges,List.reverse_cons,List.append_assoc,
        List.singleton_append,Sym2.eq_swap (a := w) (b := u)]
    · rw [List.getLastD_cons,hf,List.getLastD_cons]

theorem spine_eq (h : spine u v l t = x::a) :
    x = l.getLastD u ∧ a.getLastD x = t.getLastD v ∧
      edges x a = (edges u l).reverse ++ s(u,v) :: edges v t := by
  obtain ⟨p,hp,he,hf⟩ := unwind u l (v::t)
  obtain ⟨rfl,rfl⟩ := List.cons.inj (h.symm.trans hp)
  rw [List.getLastD_cons] at hf
  exact ⟨rfl,hf,he⟩

theorem spine_inj (eq : spine u v l t = spine x y a b) (len : l.length = a.length) :
    l = a ∧ u = x ∧ v = y ∧ t = b := by
  obtain ⟨h1,h2⟩ := List.append_inj eq (by simpa only [List.length_reverse] using len)
  simp only [List.cons.injEq] at h2
  exact ⟨List.reverse_inj.mp h1,h2⟩

theorem mark (he : e ∈ edges u l) : ∃ x y a b, spine x y a b = u::l ∧ s(x,y) = e := by
  induction l generalizing u with
  | nil => simp [edges] at he
  | cons w l ih =>
    rw [edges,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨u,w,[],l,rfl,rfl⟩
    obtain ⟨x,y,a,b,hm,eq⟩ := ih he
    exact ⟨x,y,a ++ [u],b,by simp [spine] at hm ⊢; exact hm,eq⟩

theorem within_spine {H : Edges V} (h : spine u v l t = x::a) (inc : Within H x a) :
    Within H u l ∧ Within H v t := by
  unfold Within at *
  rw [(spine_eq h).2.2] at inc
  exact ⟨fun _ he => inc _ (List.mem_append_left _ (List.mem_reverse.mpr he)),
    fun _ he => inc _ (List.mem_append_right _ (List.mem_cons_of_mem _ he))⟩

variable [DecidableEq V] {H : Edges V} {B : Blocks V} {r : Sym2 V → ℕ}
  {h : ℕ}

def line (p : Record V) := spine (Three.ends p.1).1 (Three.ends p.1).2 p.2.1 p.2.2

def Valid (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (h : ℕ) (p : Record V) :=
  SCUM H r B h (Three.ends p.1).1 (Three.ends p.1).2 p.2.1 p.2.2

variable {p q : Record V}
theorem line_inj (hp : Valid H r B h p) (hq : Valid H r B h q)
    (eq : line p = line q) : p = q := by
  obtain ⟨hl,hu,hv,ht⟩ := spine_inj eq (hp.left.trans hq.left.symm)
  have he : p.1 = q.1 := by
    exact (Three.spec p.1).symm.trans (by rw [hu,hv,Three.spec])
  cases p; cases q
  simp only at he hl ht
  subst_vars
  exact congrArg (Sigma.mk _) (Prod.ext hl ht)

theorem Valid.flat (hp : Valid H r B h p) :
    ∃ a, line p = (endpoints p).1::a ∧ a.getLastD (endpoints p).1 = (endpoints p).2 ∧
      a.length = 2*h+1 ∧ (edges (endpoints p).1 a).Nodup ∧ p.1 ∈ edges (endpoints p).1 a ∧
      ∀ e ∈ edges (endpoints p).1 a, e ∈ H ∧ r e ≤ r p.1 ∧
        (e = p.1 ∨ e ∉ partners B p.1) := by
  obtain ⟨a,eq,_⟩ := unwind (Three.ends p.1).1 p.2.1 ((Three.ends p.1).2::p.2.2)
  obtain ⟨_,hf,he⟩ := spine_eq eq
  change line p = (endpoints p).1 :: a at eq
  change edges (endpoints p).1 a = _ at he
  rw [Three.spec] at he
  refine ⟨a,eq,hf,?_,edge_nodup (eq ▸ (show (line p).Nodup from hp.simple)),?_,?_⟩
  · have len := congrArg List.length eq
    simp only [line,spine,List.length_append,List.length_reverse,List.length_cons,hp.left,
      hp.right] at len
    omega
  · rw [he]; simp
  · rw [he]
    intro e hm
    simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hm
    have mid := hp.middle
    have earlier := hp.earlier
    have out := hp.outward
    rw [chain,chain,Sym2.eq_swap (a := (Three.ends p.1).2) (b := (Three.ends p.1).1),
      Three.spec] at out
    rw [Three.spec] at mid earlier
    rcases hm with hl|rfl|ht
    · obtain ⟨hm,hr⟩ := earlier _ (List.mem_append_left _ hl)
      exact ⟨hm,hr.le,.inr (not_partner out.1.1 hl)⟩
    · exact ⟨mid,le_rfl,.inl rfl⟩
    · obtain ⟨hm,hr⟩ := earlier _ (List.mem_append_right _ ht)
      exact ⟨hm,hr.le,.inr (not_partner out.2.1 ht)⟩
end EpicFail.Odd
