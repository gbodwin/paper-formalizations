import MLWAS.Cluster
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


def Gain (G : Graph V) (H F : Edges V) (x y : V) (d : ℕ) (C : Finset V) : Prop :=
  ∃ a ∈ C, ∃ i j, Walk G F x a i ∧ Walk G F a y j ∧ i+j=d ∧ ¬ Near G H x C i

def value (G : Graph V) (A : Family V) (H F : Edges V) (x y : V) (d : ℕ) :=
  (({x,y} : Finset V) ×ˢ A).filter fun z =>
    (z.1 = x ∧ Gain G H F x y d z.2) ∨ (z.1 = y ∧ Gain G H F y x d z.2)

def slots (G : Graph V) (A : Family V) (S : Finset V) :=
  (S ×ˢ A) ×ˢ range (2*G.W+1)

def reached (G : Graph V) (A : Family V) (S : Finset V) (H : Edges V) :=
  (slots G A S).filter fun z => Near G H z.1.1 z.1.2 (base G z.1.1 z.1.2 + z.2)

theorem reached_mono (h : H ⊆ K) : reached G A S H ⊆ reached G A S K := by
  intro z hz
  obtain ⟨hs,a,ha,i,r,hi⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hs,a,ha,i,r.mono h,hi⟩

structure Ready (G : Graph V) (A : Family V) (H : Edges V) : Prop where
  sub : H ⊆ G.E
  diam : ∀ C ∈ A, Diameter G H C
  miss : ∀ a b, s(a,b) ∈ G.E → s(a,b) ∉ H → ∃ C ∈ A, a ∈ C

theorem Ready.extend (p : Ready G A H) (h : H ⊆ K) (k : K ⊆ G.E) : Ready G A K :=
  ⟨k, fun C hc => (p.diam C hc).mono h,
    fun a b e hn => p.miss a b e (fun m => hn (h m))⟩

theorem new_slot (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (hx : x ∈ S) (hc : C ∈ A) (gain : Gain G H F x y d C) :
    ∃ k, ((x,C),k) ∈ reached G A S (H ∪ F) \ reached G A S H := by
  obtain ⟨a,ha,i,j,r,q,e,hn⟩ := gain
  obtain ⟨l,u⟩ := offset sub ((p.diam _ hc).mono p.sub) short ha r q e
  refine ⟨i - base G x C,mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact mem_product.mpr ⟨mem_product.mpr ⟨hx,hc⟩,mem_range.mpr (by dsimp; omega)⟩
  · exact ⟨a,ha,i,r.mono subset_union_right,by dsimp; omega⟩
  · intro h
    apply hn
    simpa [Nat.add_sub_of_le l] using (mem_filter.mp h).2

theorem charge (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (hx : x ∈ S) (hy : y ∈ S) :
    (value G A H F x y d).card ≤
      (reached G A S (H ∪ F) \ reached G A S H).card := by
  let T := reached G A S (H ∪ F) \ reached G A S H
  apply le_trans _ (card_image_le (s := T) (f := Prod.fst))
  apply card_le_card
  rintro ⟨u,C⟩ hz
  obtain ⟨hm,hg⟩ := mem_filter.mp hz
  have hc : C ∈ A := (mem_product.mp hm).2
  change (u = x ∧ _) ∨ (u = y ∧ _) at hg
  rcases hg with ⟨rfl,g⟩ | ⟨rfl,g⟩
  · obtain ⟨k,h⟩ := new_slot p sub short hx hc g
    exact mem_image.mpr ⟨_,h,rfl⟩
  · obtain ⟨k,h⟩ := new_slot p sub short.rev hy hc g
    exact mem_image.mpr ⟨_,h,rfl⟩

/-- If neither endpoint gains, the two old routes can be joined inside C. -/
theorem touched (p : Ready G A H) (hc : C ∈ A) (a : z ∈ C)
    {i j : ℕ} (r : Walk G F x z i) (q : Walk G F z y j) (e : i+j=d)
    (bad : ¬ ∃ k, Walk G H x y k ∧ k ≤ d+2*G.W) :
    ∃ u, (u,C) ∈ value G A H F x y d := by
  by_cases h : Near G H x C i
  · have hn : ¬ Near G H y C j := by
      rintro ⟨b,hb,l,t,hl⟩
      obtain ⟨v,hv,m,w,hm⟩ := h
      obtain ⟨k,f,hk⟩ := p.diam C hc v hv b hb
      exact bad ⟨_, (w.append f).append t.rev,by omega⟩
    exact ⟨y,mem_filter.mpr ⟨mem_product.mpr ⟨by simp,hc⟩,
      Or.inr ⟨rfl,z,a,j,i,q.rev,r.rev,by omega,hn⟩⟩⟩
  exact ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨by simp,hc⟩,
    Or.inl ⟨rfl,z,a,i,j,r,q,e,h⟩⟩⟩

abbrev Token (V : Type) := (V × Finset V) × ℕ
def position (G : Graph V) (x : V) (z : Token V) := base G x z.1.2 + z.2

/-- A missing edge consumes a distinct slot, indexed by weighted prefix length. -/
theorem count_missing (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (bad : ¬ ∃ k, Walk G H x y k ∧ k ≤ d+2*G.W)
    {J : Edges V} {j : ℕ} (tail : Trace G z y j J) (inc : J ⊆ F)
    {i : ℕ} (pre : Walk G F x z i) (eq : i+j=d)
    (T : Finset (Token V))
    (has : ∀ v ∈ value G A H F x y d ×ˢ range (2*G.W+1), i ≤ position G x v → v ∈ T) :
    (J \ H).card ≤ T.card := by
  induction tail generalizing i T with
  | nil => simp
  | @cons a b c k L tail ih =>
    have ab := inc (mem_insert_self ..)
    have pos := (G.bounds _ (sub ab)).1
    have step := ih short bad (subset_insert _ _ |>.trans inc) (pre.append (.edge ab))
      (by omega)
    by_cases h : s(a,b) ∈ H
    · apply le_trans _ (step T (fun v hv l => has v hv (by omega)))
      apply card_le_card
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨(mem_insert.mp he).resolve_left (by rintro rfl; contradiction),hn⟩
    obtain ⟨C,hc,ha⟩ := p.miss a b (sub ab) h
    have suf := (Trace.cons (a := a) tail).walk.mono inc
    obtain ⟨u,hu⟩ := touched p hc ha pre suf eq bad
    obtain ⟨l,r⟩ := offset sub ((p.diam _ hc).mono p.sub) short ha pre suf eq
    let v : Token V := ((u,C),i-base G x C)
    have hv : position G x v = i := Nat.add_sub_of_le l
    have mem : v ∈ T := has v (mem_product.mpr ⟨hu,mem_range.mpr (by dsimp [v]; omega)⟩) hv.ge
    have le := step (T.erase v) (by
      intro w hw hpos
      refine mem_erase.mpr ⟨?_,has w hw (by omega)⟩
      rintro rfl
      omega)
    have bound : (insert s(a,b) L \ H) ⊆ insert s(a,b) (L \ H) := by
      intro e he
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact mem_insert.mpr ((mem_insert.mp he).imp_right fun he => mem_sdiff.mpr ⟨he,hn⟩)
    apply (card_le_card bound).trans
    apply (card_insert_le ..).trans
    rw [card_erase_of_mem mem] at le
    have := card_pos.mpr ⟨_,mem⟩
    omega


def buy (G : Graph V) (A : Family V) (H F : Edges V) (x y : V) (d : ℕ) :=
  if (F \ H).card ≤ (value G A H F x y d).card * (2*G.W+1) then H ∪ F else H

def Progress (G : Graph V) (A : Family V) (S : Finset V) (H K : Edges V) :=
  H ⊆ K ∧ Ready G A K ∧
    K.card + (reached G A S H).card * (2*G.W+1) ≤
    H.card + (reached G A S K).card * (2*G.W+1)

theorem bought (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (trace : Trace G x y d F) (hx : x ∈ S) (hy : y ∈ S) :
    Progress G A S H (buy G A H F x y d) ∧ Covers G (buy G A H F x y d) (2*G.W) x y := by
  unfold buy
  split
  next h =>
    have c := h.trans (Nat.mul_le_mul_right _ (charge p sub short hx hy))
    have e := card_sdiff_add_card_eq_card
      (reached_mono (G := G) (A := A) (S := S) (subset_union_left (s₁ := H) (s₂ := F)))
    have f := card_sdiff_add_card F H
    rw [union_comm] at f
    refine ⟨⟨subset_union_left,p.extend subset_union_left (union_subset p.sub sub),?_⟩,?_⟩
    · rw [← e, Nat.add_mul]
      omega
    · exact fun k q => ⟨_,trace.walk.mono subset_union_right,(short k q).trans (Nat.le_add_right ..)⟩
  next h =>
    refine ⟨⟨Subset.rfl,p,le_rfl⟩,?_⟩
    intro k q
    have hgood : ∃ j, Walk G H x y j ∧ j ≤ d+2*G.W := by
      by_contra bad
      apply h
      have b := count_missing p sub short bad trace Subset.rfl (.nil _) (by simp)
        (value G A H F x y d ×ˢ range (2*G.W+1)) (fun _ hv _ => hv)
      simpa only [card_product,card_range] using b
    obtain ⟨j,r,hj⟩ := hgood
    exact ⟨_,r,hj.trans (Nat.add_le_add_right (short k q) _)⟩

/-- Choice fixes the tie breaking among shortest walks. -/
def step (G : Graph V) (A : Family V) (H : Edges V) (x y : V) : Edges V :=
  if h : ∃ d, Walk G G.E x y d then
    buy G A H (shortest h).choose_spec.choose x y (shortest h).choose
  else H

theorem step_spec (p : Ready G A H) (hx : x ∈ S) (hy : y ∈ S) :
    Progress G A S H (step G A H x y) ∧ Covers G (step G A H x y) (2*G.W) x y := by
  unfold step
  split
  next h =>
    have e := (shortest h).choose_spec.choose_spec
    exact bought p e.1 e.2.2 e.2.1 hx hy
  next h => exact ⟨⟨Subset.rfl,p,le_rfl⟩,fun d r => (h ⟨d,r⟩).elim⟩

def run (G : Graph V) (A : Family V) (H : Edges V) : List (V × V) → Edges V
  | [] => H
  | (x,y)::l => run G A (step G A H x y) l

theorem run_spec (p : Ready G A H) (l : List (V × V))
    (hs : ∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S) :
    Progress G A S H (run G A H l) ∧
      ∀ a ∈ l, Covers G (run G A H l) (2*G.W) a.1 a.2 := by
  induction l generalizing H with
  | nil => exact ⟨⟨Subset.rfl,p,le_rfl⟩,by simp⟩
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨hx,hy⟩ := hs _ (List.mem_cons_self ..)
    change x ∈ S at hx
    change y ∈ S at hy
    obtain ⟨⟨h₁,h₂,h₃⟩,c⟩ := step_spec p hx hy
    obtain ⟨⟨j₁,j₂,j₃⟩,cc⟩ := ih h₂ (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    rw [run]
    refine ⟨⟨h₁.trans j₁,j₂,by omega⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact c.mono j₁
    · exact cc a ha

variable [Fintype V]

def pairs (S : Finset V) : List (V × V) :=
  ((S ×ˢ S).filter fun a => Fintype.equivFin V a.1 < Fintype.equivFin V a.2).toList

theorem lemma_one (p : Phase G t univ A H) (S : Finset V) :
    Spans G (run G A H (pairs S)) (2*G.W) S ∧
    (run G A H (pairs S)).card ≤ Fintype.card V * t + Fintype.card V * (t+1) +
      S.card * A.card * (2*G.W+1) * (2*G.W+1) ∧ A.card*t ≤ Fintype.card V := by
  obtain ⟨sub,diam,miss⟩ := p.valid
  have ready : Ready G A H := ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  obtain ⟨⟨_,out,cost⟩,cov⟩ := run_spec ready (pairs S) (S := S)
    fun a ha => mem_product.mp (mem_filter.mp (mem_toList.mp ha)).1
  refine ⟨⟨out.sub,?_⟩,?_,by simpa using p.count.1⟩
  · intro a ha b hb
    rcases lt_trichotomy (Fintype.equivFin V a) (Fintype.equivFin V b) with h|h|h
    · exact cov (a,b) (mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩))
    · obtain rfl := (Fintype.equivFin V).injective h
      exact Covers.self
    · exact (cov (b,a) (mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,h⟩))).rev
  · have c := p.count.2
    rw [card_univ] at c
    have l : (reached G A S (run G A H (pairs S))).card ≤ S.card * A.card * (2*G.W+1) := by
      apply (card_filter_le ..).trans
      simp [slots]
    exact (Nat.le_add_right ..).trans (cost.trans (Nat.add_le_add c (Nat.mul_le_mul_right _ l)))

end
end MLWAS
