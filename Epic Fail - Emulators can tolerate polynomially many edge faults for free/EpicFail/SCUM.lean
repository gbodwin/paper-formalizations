import EpicFail.Arms

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H J : Edges V} {B : Blocks V}
  {u v : V} {l t : List V} {r : Sym2 V → ℕ} {h m q D : ℕ} {F : Finset V}

/-- Edges along an oriented leg, with the initial vertex supplied separately. -/
def edges (u : V) : List V → List (Sym2 V)
  | [] => []
  | v :: vs => s(u,v) :: edges v vs

def chain (B : Blocks V) (u : V) : List V → Prop
  | [] => True
  | v :: vs => (∀ z ∈ vs, z ∉ forbidden B s(u,v)) ∧ chain B v vs

/-- Definition 6 with odd length 2h+1. Walk from the reverse of l via u,v
and then along t. The two chains begin by traversing the middle edge. -/
structure SCUM (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V)
    (h : ℕ) (u v : V) (l t : List V) : Prop where
  left : l.length = h
  right : t.length = h
  simple : (l.reverse ++ u :: v :: t).Nodup
  middle : s(u,v) ∈ H
  earlier : ∀ e ∈ edges u l ++ edges v t, e ∈ H ∧ r e < r s(u,v)
  outward : chain B v (u :: l) ∧ chain B u (v :: t)

variable [Fintype V]

theorem arm_spec (hl : l ∈ arms J B u F h) :
    l.Nodup ∧ (∀ x ∈ l, x ∉ F) ∧ chain B u l ∧
    ∀ e ∈ edges u l, e ∈ J := by
  induction h generalizing u F l with
  | zero => simp [arms] at hl; simp [hl,chain,edges]
  | succ h ih =>
    rw [arms] at hl
    obtain ⟨w,hw,hw'⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw'
    obtain ⟨hwj,hwn⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨nd,avoid,ch,inc⟩ := ih ha
    simp only [next,Finset.mem_insert,Finset.mem_union,not_or] at avoid
    refine ⟨List.nodup_cons.mpr ⟨fun hm => (avoid w hm).1 rfl,nd⟩,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hwn
      · exact (avoid x hx).2.1
    · exact ⟨fun z hz => (avoid z hz).2.2,ch⟩
    · intro e he
      rw [edges,List.mem_cons] at he
      rcases he with rfl|he
      · exact (Finset.mem_filter.mp hwj).2
      · exact inc _ he

omit [Fintype V] [DecidableEq V] in
theorem edges_end {e : Sym2 V} (he : e ∈ edges u l) : ∃ x ∈ l, x ∈ e := by
  induction l generalizing u with
  | nil => simp [edges] at he
  | cons a l ih =>
    rw [edges,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨a,by simp,by simp⟩
    obtain ⟨x,hx,h⟩ := ih he
    exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

theorem generated (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (sub : J ⊆ H) (mid : s(u,v) ∈ J) (latest : ∀ e ∈ J, r e ≤ r s(u,v))
    (hp : (l,t) ∈ doubleArms J B u v h) : SCUM H r B h u v l t := by
  obtain ⟨a,ha,hab⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨na,fa,ca,ia⟩ := arm_spec ha
  obtain ⟨nb,fb,cb,ib⟩ := arm_spec hb
  have uv : u ≠ v := by rintro rfl; exact simple _ (sub mid)
  simp only [roots,Finset.mem_insert,Finset.mem_union,List.mem_toFinset,not_or] at fa fb
  refine ⟨arm_length ha,arm_length hb,?_,sub mid,?_,?_⟩
  · rw [List.nodup_append,List.nodup_reverse]
    refine ⟨na,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨uv,fun hu => (fb u hu).1.1 rfl⟩,fun hv => (fb v hv).1.2.1 rfl,nb⟩
    · intro x hx y hy eq
      subst y
      have hx' := List.mem_reverse.mp hx
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (fa _ hx').1 rfl
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (fa _ hx').2.1 rfl
      exact (fb _ hy).2 hx'
  · intro e he
    have both : e ∈ J ∧ ∃ x ∈ e, x ≠ u ∧ x ≠ v := by
      rcases List.mem_append.mp he with h|h
      · obtain ⟨x,hx,xe⟩ := edges_end h
        exact ⟨ia e h,x,xe,(fa x hx).1,(fa x hx).2.1⟩
      · obtain ⟨x,hx,xe⟩ := edges_end h
        exact ⟨ib e h,x,xe,(fb x hx).1.1,(fb x hx).1.2.1⟩
    obtain ⟨hj,x,hx,xu,xv⟩ := both
    refine ⟨sub hj,lt_of_le_of_ne (latest e hj) ?_⟩
    intro eq
    rw [hi (sub hj) (sub mid) eq,Sym2.mem_iff] at hx
    exact hx.elim xu xv
  · rw [chain,chain,Sym2.eq_swap (a := v) (b := u)]
    exact ⟨⟨fun x hx => (fa x hx).2.2,ca⟩,fun x hx => (fb x hx).1.2.2,cb⟩


/-- Lemma 4.4 in terms of the degree threshold D and branching factor q.
Each index (e,l,t) determines one simple path with a fixed orientation of
its middle edge. No path is identified solely by its endpoints. -/
theorem counting (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (bound : ∀ e ∈ H, (partners B e).card ≤ m)
    (hd : 2*Fintype.card V*D ≤ H.card) (cap : 2*m+2 + (2*m+2)*h + q ≤ D) :
    ∃ P : Sym2 V → Finset (List V × List V),
      (∀ e ∈ H, ∀ p ∈ P e, SCUM H r B h (Three.ends e).1 (Three.ends e).2 p.1 p.2) ∧
      H.card*q^(2*h) ≤ 2 * ∑ e ∈ H, (P e).card := by
  classical
  have ex : ∀ e : Sym2 V, ∃ S : Finset (List V × List V),
      (∀ p ∈ S, SCUM H r B h (Three.ends e).1 (Three.ends e).2 p.1 p.2) ∧
      (e ∈ cores H r D → q^(2*h) ≤ S.card) := by
    intro e
    by_cases he : e ∈ cores H r D
    · obtain ⟨_,J,sub,hj,latest,dense⟩ := Finset.mem_filter.mp he
      have mid : s((Three.ends e).1,(Three.ends e).2) ∈ J := by rw [Three.spec]; exact hj
      refine ⟨doubleArms J B _ _ h,?_,fun _ =>
        double_count dense (fun a ha => bound a (sub ha)) mid cap⟩
      rintro ⟨a,b⟩ hp
      exact generated simple hi sub mid (by rw [Three.spec]; exact latest) hp
    · exact ⟨∅,by simp [he]⟩
  choose P hP using ex
  refine ⟨P,fun e _ => (hP e).1,?_⟩
  refine (Nat.mul_le_mul_right _ (core_half r hd)).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have sub : cores H r D ⊆ H := Finset.filter_subset _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun e he => (hP e).2 he

end EpicFail.Odd
