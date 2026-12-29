prelude
import Traces

/-! From gap occurrences to an auxiliary simple graph. -/
namespace Ports
open JointCover Fabric Host Transfer SparseHost Traces
variable {E V : Type} {a b t : Pin E} {xs : List (Pin E)}
  {F : List E} {gs : List (Gap E)} {d L C ell M : Nat} {p : Code E}

theorem gap_size (a b : Pin E) (xs : List (Pin E)) :
    (gaps a b xs).length = xs.length + 1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons v ys ih => rw [gaps,List.length_cons,ih,List.length_cons]

theorem count_names (F : List E) (d : Nat) : (names F d).length = F.length*d := by
  induction F with
  | nil => simp [names]
  | cons a l ih =>
    change ((List.range d).map (Prod.mk a) ++ names l d).length = _
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem count_ports [DecidableEq E] (h : Valid F d L C p) :
    (graph F d p).length ≤ F.length*d*(L+1) := by
  rw [← count_names]
  exact length_budget (fun j hj => by
    rw [row,gap_size]
    exact Nat.succ_le_succ (h.bound j hj))

theorem supported (hx : a.1 ∈ F) (hy : b.1 ∈ F) (hs : ∀ v ∈ xs, v.1 ∈ F)
    {g : Gap E} (hg : g ∈ gaps a b xs) : g.1.1 ∈ F ∧ g.2.1 ∈ F := by
  induction xs generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp hg; exact ⟨hx,hy⟩
  | cons v tail ih =>
    have hv := hs v (by simp)
    rcases List.mem_cons.mp hg with rfl | hr
    · exact ⟨hx,hv⟩
    · exact ih (a := opp v) hv (fun z hz => hs z (by simp [hz])) hr

variable [DecidableEq E]

theorem active (h : Valid F d L C p) {g : Gap E} (hg : g ∈ graph F d p) :
    g.1.1 ∈ F ∧ g.2.1 ∈ F := by
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hg
  have h0 : j.1 ∈ F := by
    obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    exact he
  exact supported (a := (j.1,false)) (b := (j.1,true)) h0 h0 (h.support j hj) hm

theorem opposite (a t : Pin E) : hit t a + hit t (opp a) = hit t.1 a.1 := by
  obtain ⟨e,i⟩ := a
  obtain ⟨r,k⟩ := t
  cases i <;> cases k <;> by_cases h : e = r <;> simp [hit,opp,h]

theorem gap_lower (a b t : Pin E) (xs : List (Pin E)) (he : a = t ∨ b = t) :
    1 ≤ load id (gaps a b xs) t := by
  unfold load
  induction xs generalizing a with
  | nil => simp [gaps,incident,he]
  | cons v tail ih =>
    rw [gaps,mcons]
    rcases he with h | h
    · simp [incident,h]
    · exact Nat.le_trans (ih (opp v) (.inr h)) (Nat.le_add_left _ _)

theorem gap_upper (a b t : Pin E) (xs : List (Pin E)) :
    load id (gaps a b xs) t ≤ hit t a + hit t b + mass xs (fun x => hit t.1 x.1) := by
  have base (x y : Pin E) : incident id t (x,y) ≤ hit t x + hit t y := by
    by_cases hx : x = t <;> by_cases hy : y = t <;> simp [hit,incident,hx,hy]
  unfold load
  induction xs generalizing a with
  | nil => simpa only [gaps,mcons,mnil,Nat.add_zero] using base a b
  | cons v tail ih =>
    rw [gaps,mcons,mcons]
    have h := ih (opp v)
    have hi := base a v
    have ho := opposite v t
    omega

theorem pin_range (hn : F.Nodup) (h : Valid F d L C p) (ht : t.1 ∈ F) :
    d ≤ load id (graph F d p) t ∧ load id (graph F d p) t ≤ d+C := by
  have heq : mass (names F d) (fun j => hit t.1 j.1) = d := by
    rw [name_mass]
    have lo : 1 ≤ mass F (hit t.1) := by simpa [hit] using summand ht (hit t.1)
    rw [Nat.le_antisymm (oneHit hn _) lo,Nat.one_mul]
  unfold graph load
  rw [mjoin]
  constructor
  · conv => lhs; rw [← heq]
    apply mono
    intro j _
    by_cases he : j.1 = t.1
    · rw [show hit t.1 j.1 = 1 by simp [hit,he]]
      apply gap_lower
      obtain ⟨e,i⟩ := t
      cases i <;> simp_all only [true_or,or_true,Prod.mk.injEq]
    · simp [hit,he]
  · apply Nat.le_trans _ (Nat.add_le_add (Nat.le_of_eq heq) (h.cap t.1))
    rw [← mplus]
    apply mono
    intro j _
    have hi := gap_upper (j.1,false) (j.1,true) t (p j)
    have he := opposite (j.1,false) t
    change hit t (j.1,false) + hit t (j.1,true) = hit t.1 j.1 at he
    rw [he] at hi
    exact hi

abbrev Node (E : Type) := Sum (Pin E) (Gap E × Nat)
def bag (gs : List (Gap E)) (t : Pin E) : List (Node E) :=
  Sum.inl t :: ((gs.zipIdx.filter fun z => decide (z.1.1 = t ∨ z.1.2 = t)).map Sum.inr)

def On (gs : List (Gap E)) (F : List E) (v : Node E) :=
  ∃ t : Pin E, t.1 ∈ F ∧ v ∈ bag gs t

def Joined (gs : List (Gap E)) (F : List E) (v w : Node E) :=
  ∃ t : Pin E, t.1 ∈ F ∧ v ∈ bag gs t ∧ w ∈ bag gs t

def Adj (gs : List (Gap E)) (F : List E) (v w : Node E) :=
  v ≠ w ∧ (Joined gs F v w ∨
    ∃ t : Pin E, t.1 ∈ F ∧ v = .inl t ∧ w = .inl (opp t))

theorem mem_center : Sum.inl a ∈ bag gs b ↔ a = b := by simp [bag]

theorem mem_port {z : Gap E × Nat} :
    Sum.inr z ∈ bag gs t ↔ z ∈ gs.zipIdx ∧ (z.1.1 = t ∨ z.1.2 = t) := by
  simp [bag]

theorem bag_size (gs : List (Gap E)) (t : Pin E) :
    (bag gs t).length = load id gs t + 1 := by
  have h (zs : List (Gap E × Nat)) :
      (zs.filter (fun z => decide (z.1.1 = t ∨ z.1.2 = t))).length =
        load id (zs.map Prod.fst) t := by
    unfold load
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.filter_cons,List.map_cons,mcons,← ih]
      by_cases he : z.1.1 = t ∨ z.1.2 = t <;> simp [incident,he,Nat.add_comm]
  simp only [bag,List.length_cons,List.length_map,h,List.zipIdx_map_fst]

theorem bag_unique (gs : List (Gap E)) (t : Pin E) : (bag gs t).Nodup := by
  have hi : (gs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  have hz : gs.zipIdx.Nodup := List.Pairwise.imp
    (fun _eq h => _eq (congrArg Prod.snd h)) (List.pairwise_map.mp hi)
  apply List.nodup_cons.mpr
  exact ⟨by simp, Grid.uniqMap (List.filter_sublist.nodup hz) (by simp)⟩

variable {v w : Node E}
theorem at_least (hn : F.Nodup) (h : Valid F d L C p) (hv : On (graph F d p) F v) :
    ∃ ns : List (Node E), ns.Nodup ∧ d ≤ ns.length ∧ ∀ w ∈ ns, Adj (graph F d p) F v w := by
  obtain ⟨t,ht,hm⟩ := hv
  refine ⟨(bag (graph F d p) t).erase v,
    List.erase_sublist.nodup (bag_unique _ _),?_,?_⟩
  · rw [List.length_erase_of_mem hm,bag_size,Nat.add_sub_cancel]
    exact (pin_range hn h ht).1
  · intro w hw
    have hne : v ≠ w := by
      intro he
      subst w
      exact (bag_unique _ _).not_mem_erase hw
    exact ⟨hne,.inl ⟨t,ht,hm,(List.mem_erase_of_ne (Ne.symm hne)).mp hw⟩⟩

theorem at_most (hn : F.Nodup) (h : Valid F d L C p) (v : Node E) :
    ∃ ns : List (Node E), ns.length ≤ 2*(d+C+1) ∧
      ∀ w, Adj (graph F d p) F v w → w ∈ ns := by
  let gs := graph F d p
  let box := fun t : Pin E => if t.1 ∈ F then bag gs t else []
  have bound (t) : (box t).length ≤ d+C+1 := by
    unfold box
    split
    next ht => rw [bag_size]; exact Nat.succ_le_succ (pin_range hn h ht).2
    next => simp
  cases v with
  | inl a =>
    refine ⟨Sum.inl (opp a) :: box a,by rw [List.length_cons]; have := bound a; omega,?_⟩
    intro w hw
    rcases hw.2 with ⟨t,ht,h1,h2⟩|⟨t,_,h1,h2⟩
    · obtain rfl := mem_center.mp h1
      exact List.mem_cons.mpr (.inr (by simpa [box,ht,gs] using h2))
    · obtain rfl := Sum.inl.inj h1
      exact List.mem_cons.mpr (.inl h2)
  | inr z =>
    refine ⟨box z.1.1 ++ box z.1.2,?_,?_⟩
    · rw [List.length_append,Nat.two_mul]; exact Nat.add_le_add (bound _) (bound _)
    intro w hw
    rcases hw.2 with ⟨t,ht,h1,h2⟩|⟨_,_,h1,_⟩
    · have hm : w ∈ box t := by simpa [box,ht,gs] using h2
      apply List.mem_append.mpr
      rcases (mem_port.mp h1).2 with he|he
      · exact .inl (he.symm ▸ hm)
      · exact .inr (he.symm ▸ hm)
    · contradiction

theorem cover_size (h : Valid F d L C p) :
    ∃ ns : List (Node E), ns.length ≤ F.length*2 + F.length*d*(L+1) ∧
      ∀ v, On (graph F d p) F v → v ∈ ns := by
  let gs := graph F d p
  refine ⟨(F.map fun e => .inl (e,false)) ++ (F.map fun e => .inl (e,true)) ++
    (gs.zipIdx.map Sum.inr),?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_zipIdx,Nat.mul_two]
    exact Nat.add_le_add_left (count_ports h) _
  · intro v hv
    obtain ⟨t,ht,hm⟩ := hv
    cases v with
    | inl a =>
      obtain rfl := mem_center.mp hm
      obtain ⟨e,i⟩ := a
      change e ∈ F at ht
      cases i <;> simp [ht]
    | inr z =>
      exact List.mem_append.mpr (.inr (List.mem_map_of_mem (mem_port.mp hm).1))

/-- Distance in the union of cliques after removing the center matching.
Reflexive steps are harmless for an upper bound. -/
inductive Safe (gs : List (Gap E)) (F : List E) : Node E → Node E → Nat → Prop
  | stop {v : Node E} : Safe gs F v v 0
  | step {v w z : Node E} {k : Nat} (h : Joined gs F v w) (s : Safe gs F w z k) :
      Safe gs F v z (k+1)

theorem through (hv : v ∈ bag gs a) (hw : v ∈ bag gs b) : AtMost id gs 1 (a,b) := by
  cases v with
  | inl t =>
    obtain rfl := mem_center.mp hv
    obtain rfl := mem_center.mp hw
    exact stay _ _ _ _
  | inr z =>
    obtain ⟨hz,h1⟩ := mem_port.mp hv
    have hm : z.1 ∈ gs := by
      have h := List.mem_map_of_mem (f := Prod.fst) hz
      rwa [List.zipIdx_map_fst] at h
    have hh : AtMost id gs 1 (z.1.1,z.1.2) := single_edge hm (Nat.le_refl _)
    rcases h1 with h|h <;> rcases (mem_port.mp hw).2 with i|i <;> rw [← h,← i]
    · exact stay _ _ _ _
    · exact hh
    · exact rev hh
    · exact stay _ _ _ _

theorem project_safe {k : Nat} (h : Safe gs F v (.inl b) k)
    (ha : v ∈ bag gs a) : AtMost id gs k (a,b) := by
  generalize he : Sum.inl b = z at h
  induction h generalizing a with
  | stop =>
    rw [← he] at ha
    obtain rfl := mem_center.mp ha
    exact stay _ _ _ _
  | step h _ ih =>
    obtain ⟨t,_,h1,h2⟩ := h
    exact chain (through ha h1) (ih h2 he) (by omega)

def Regular (F : List E) (gs : List (Gap E)) (N lo hi : Nat) : Prop :=
  (∃ ns : List (Node E), ns.length ≤ N ∧ ∀ v, On gs F v → v ∈ ns) ∧
  (∀ v, On gs F v → ∃ ns : List (Node E), ns.Nodup ∧ lo ≤ ns.length ∧
    ∀ w ∈ ns, Adj gs F v w) ∧
  (∀ v, ∃ ns : List (Node E), ns.length ≤ hi ∧ ∀ w, Adj gs F v w → w ∈ ns)

/-- Restricted rigidity premise on the explicit family of port graphs.
The expansion argument identifying these as one-hop hosts is in REVIEW.md. -/
def MatchingRepair (E : Type) [DecidableEq E] (M d L C ell : Nat) : Prop :=
  ∀ F : List E, F.Nodup → F.length ≤ M → ∀ p : Code E, Valid F d L C p →
    Regular F (graph F d p) (M*2 + M*d*(L+1)) d (2*(d+C+1)) →
    ∀ e ∈ F, ∃ k ≤ ell, Safe (graph F d p) F (.inl (e,false)) (.inl (e,true)) k

theorem reduce (hr : MatchingRepair E M d L C ell) : Repair E M d L C ell := by
  intro F hn hs p hp e he
  obtain ⟨ns,hl,hsub⟩ := cover_size hp
  have hc := Nat.add_le_add (Nat.mul_le_mul_right 2 hs)
    (Nat.mul_le_mul_right (L+1) (Nat.mul_le_mul_right d hs))
  obtain ⟨k,hk,path⟩ := hr F hn hs p hp
    ⟨⟨ns,Nat.le_trans hl hc,hsub⟩,fun _ => at_least hn hp,at_most hn hp⟩ e he
  exact enlarge (fun _ h => h) hk (project_safe path (mem_center.mpr rfl))

theorem matching_transfer [DecidableEq V] {vs : List V} {f m u : Nat}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u))
    (hf : 0 < f) (hpos : 1 ≤ ell)
    (repair : MatchingRepair E (vs.length*vs.length) (m*outC vs.length f m u)
      (outL u) (outC vs.length f m u) ell) :
    ∃ H, H.length ≤ sparsity vs.length f m u ∧
      FaultSpanner phys input H f (outL u*(ell*outL u)) :=
  spanner phys input hv hn inj loopless hm hu hs hf hpos (reduce repair)
end Ports
