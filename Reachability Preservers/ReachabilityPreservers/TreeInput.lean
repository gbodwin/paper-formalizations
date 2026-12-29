import ReachabilityPreservers.CutsList
namespace ReachabilityPreservers.MDGC
open FM Run Finset
variable {V : Type*}

def slots (a : Addr) : Tree V → List Addr
  | .nil | .leaf _ => []
  | .gate _ _ t => a :: slots (false::a) t
  | .fork l r => slots (false::a) l ++ slots (true::a) r

def boundsList (a : Addr) (p : Expr Addr) : Tree V → List (Expr Addr)
  | .nil | .leaf _ => []
  | .gate _ _ t => (fun x => x a) :: (fun x => p x-x a) ::
      boundsList (false::a) (fun x => x a) t
  | .fork l r => boundsList (false::a) p l ++ boundsList (true::a) p r

theorem slots_fill (t : Tree V) (a : Addr) (x y : Rates) (m : ∀ i ∈ slots a t, x i = y i) :
    fill x a t = fill y a t := by
  induction t generalizing a with
  | nil | leaf => rfl
  | gate E q t i =>
    simp only [slots,List.forall_mem_cons] at m
    rw [fill,fill,m.1,i _ m.2]
  | fork l r i j =>
    simp only [slots,List.forall_mem_append] at m
    rw [fill,fill,i _ m.1,j _ m.2]

theorem boundsList_iff (t : Tree V) (a : Addr) (p : Expr Addr) (x : Rates) :
    (∀ f ∈ boundsList a p t, 0 ≤ f x) ↔ nested (p x) (fill x a t) := by
  induction t generalizing a p <;>
    simp [boundsList,fill,nested,sub_nonneg,or_imp,forall_and, *]

theorem listed (t : Tree V) (a : Addr) (p : Expr Addr) (h : Aff p) :
    ∀ f ∈ boundsList a p t, Aff f ∧
      ∀ x y, p x = p y → (∀ i ∈ slots a t, x i = y i) → f x = f y := by
  induction t generalizing a p with
  | nil | leaf => simp [boundsList]
  | gate E q t i =>
    simp only [boundsList,slots,List.forall_mem_cons]
    refine ⟨⟨coord a,fun _ _ _ m => m.1⟩,⟨h.sub (coord a),fun _ _ e m =>
      congrArg₂ (· - ·) e m.1⟩,?_⟩
    intro f m
    have b := i _ _ (coord a) f m
    exact ⟨b.1,fun x y _ n => b.2 x y n.1 n.2⟩
  | fork l r i j =>
    simp only [boundsList,slots,List.forall_mem_append]
    exact ⟨fun f m => ⟨(i _ p h f m).1,fun x y e n => (i _ p h f m).2 x y e n.1⟩,
      fun f m => ⟨(j _ p h f m).1,fun x y e n => (j _ p h f m).2 x y e n.2⟩⟩

variable [LinearOrder V]

def branch (p : V × V) (b : Bool × Rates) (t : Tree V) :=
  if b.1 then support (true,p.2) b.2 1 t else support (false,p.1) b.2 1 t

def cutRow (t : Tree V) (Q : Graph V) (b : CutPlan V) (x : Rates) :=
  (∑ p ∈ Q, branch p (b p) (fill x [] t)) - 1

theorem branch_min (t : Tree V) (p : V × V) :
    ∃ b : Bool × Rates, b.2 ∈ cuts t ∧ branch p b t =
      min (load (false,p.1) 1 t) (load (true,p.2) 1 t) := by
  rcases le_total (load (false,p.1) 1 t) (load (true,p.2) 1 t) with l|l
  · obtain ⟨k,m,e⟩ := cut_hit (false,p.1) t 1
    exact ⟨(false,k),m,e.trans (min_eq_left l).symm⟩
  obtain ⟨k,m,e⟩ := cut_hit (true,p.2) t 1
  exact ⟨(true,k),m,e.trans (min_eq_right l).symm⟩

theorem branch_ge (t : Tree V) (p : V × V) (b : Bool × Rates) :
    min (load (false,p.1) 1 t) (load (true,p.2) 1 t) ≤ branch p b t := by
  unfold branch
  split
  · exact min_le_of_right_le (load_le _ _ _ _)
  exact min_le_of_left_le (load_le _ _ _ _)

variable [Fintype V]

def treeLP (t : Tree V) (Q : Graph V) : Problem Addr (CutPlan V) :=
  ⟨slots [] t,boundsList [] (fun _ => 1) t,choices t (Network.edges Q),
   cutRow t Q,fun x => bill (fill x [] t)⟩

theorem list_norm (t : Tree V) (Q : Graph V) (x : Rates) :
    (∀ b ∈ (treeLP t Q).labs, 0 ≤ cutRow t Q b x) ↔ 1 ≤ funds (fill x [] t) Q := by
  constructor
  · intro a
    choose h m w using branch_min (fill x [] t)
    obtain ⟨b,u,v⟩ := covers t (Network.edges Q) h
      (fun p _ => by simpa only [cuts_fill] using m p)
    have e := sub_nonneg.mp (a b u)
    apply e.trans
    exact sum_le_sum fun p n => by rw [v p (Network.mem_edges.mpr n),w]
  intro a b _
  exact sub_nonneg.mpr (a.trans (sum_le_sum fun p _ => branch_ge _ p _))

theorem tree_ready {t : Tree V} {Q : Graph V} (h : ∃ u, Feasible t u Q) : (treeLP t Q).Ready := by
  constructor
  · intro f m
    have z := listed t [] _ (const 1) f m
    exact ⟨z.1,fun x y e => z.2 x y rfl (fun _ n => e _ (List.mem_toFinset.mpr n))⟩
  · intro b _
    refine ⟨(sigma Q (fun p x => branch p (b p) (fill x [] t)) ?_).sub (const 1),?_⟩
    · intro p _
      by_cases l : (b p).1 = true <;> simp only [branch,l,↓reduceIte]
      · exact affine_support _ _ _ _ (const 1)
      exact affine_support _ _ _ _ (const 1)
    intro x y e
    change cutRow t Q b x = cutRow t Q b y
    rw [cutRow,cutRow,slots_fill t [] x y (fun _ n => e _ (List.mem_toFinset.mpr n))]
  · exact ⟨bill_aff t [],fun x y e =>
      congrArg bill (slots_fill t [] x y (fun _ n => e _ (List.mem_toFinset.mpr n)))⟩
  · obtain ⟨u,a,b,c⟩ := h
    obtain ⟨x,w⟩ := realized a
    exact ⟨x,(boundsList_iff t [] (fun _ => 1) x).mpr (by rw [w];exact b),
      (list_norm t Q x).mpr (by rw [w];exact c)⟩
  intro x e
  exact bill_nn ((boundsList_iff t [] (fun _ => 1) x).mp e)
end ReachabilityPreservers.MDGC
