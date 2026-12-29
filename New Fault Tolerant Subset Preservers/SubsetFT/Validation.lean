import SubsetFT.Checks
import SubsetFT.Undirected
import SubsetFT.Compute
import SubsetFT.DistanceReview
import SubsetFT.Outside
import SubsetFT.SinglePair
import SubsetFT.Escape
import SubsetFT.MultiTarget
import SubsetFT.Conditional
import SubsetFT.Scope
import SubsetFT.Selected
import SubsetFT.ShortBlock
import SubsetFT.Boundary
import SubsetFT.Assembly
import SubsetFT.Exhaustive
import SubsetFT.Reduction
import SubsetFT.Slope
import SubsetFT.SlopePath
import SubsetFT.SlopeForce
import SubsetFT.SlopeBound
import SubsetFT.OrderFree
import SubsetFT.Repair32
import SubsetFT.Repair33
import SubsetFT.Signed
import SubsetFT.Repair34
import SubsetFT.LongEscape
import SubsetFT.Sampling
import SubsetFT.RawBound
import SubsetFT.ExactConnector
import SubsetFT.DagSix
import SubsetFT.Bernoulli
import SubsetFT.Expected
import SubsetFT.SampledUnion
import SubsetFT.Charged
import SubsetFT.LongUnion
import SubsetFT.SampleBank
import SubsetFT.Sampled29
import SubsetFT.RouteWindows
import SubsetFT.WindowMass
import SubsetFT.ConditionalSize
import SubsetFT.Sandwich
import SubsetFT.Random16
import SubsetFT.Assembly15
import SubsetFT.Paper14
import SubsetFT.Uniform
import SubsetFT.Decay
import SubsetFT.Exceptions
import SubsetFT.Spacing
import SubsetFT.RandomSplits
import SubsetFT.Random33
import SubsetFT.IsolatedEnds
import SubsetFT.ChosenHubs
import SubsetFT.ChosenPairs
import SubsetFT.SampleRate
import SubsetFT.RouteTable
import SubsetFT.RandomRectangle
import SubsetFT.Overlap
import SubsetFT.Disjoint
import SubsetFT.LastMark
import SubsetFT.TerminalFaults
import SubsetFT.SuffixUnion
import SubsetFT.SuffixCore
import SubsetFT.OneEnd
import SubsetFT.FlipSelection
import SubsetFT.SmallSide
import SubsetFT.Oriented
import SubsetFT.Paper23
import SubsetFT.DenseCore
import SubsetFT.OrientationGap
import SubsetFT.BlockPrice
import SubsetFT.OneCut
import SubsetFT.CutGroups
import SubsetFT.FaultBands
import SubsetFT.ChargeSum
import SubsetFT.TwoBills
import SubsetFT.FitBands
import SubsetFT.UnitRanks
import SubsetFT.EndRecord
import SubsetFT.ListedEnds
import SubsetFT.RecordedBlock
import SubsetFT.PaperBlock
import SubsetFT.ChosenTree
import SubsetFT.ProjectionOrder
import SubsetFT.GroupBoundary
import SubsetFT.ExactGroups
import SubsetFT.PrintedBands
import SubsetFT.OutModel
import SubsetFT.OutBypass
import SubsetFT.BypassCost
import SubsetFT.OutDraw
import SubsetFT.OutFailure
import SubsetFT.LastOutside
import SubsetFT.TreeConnector
import SubsetFT.ArmInput
import SubsetFT.ArmTie
import SubsetFT.ArmExtraction
import SubsetFT.OmittedLeaf
import SubsetFT.EmptySuffix
import SubsetFT.BranchFault
import SubsetFT.CoreFailure
import SubsetFT.CoreRepair
import SubsetFT.LeafParameters
import SubsetFT.MissingTrees
import SubsetFT.SpokeModel
import SubsetFT.SpokeBudget
import SubsetFT.SpokePath
import SubsetFT.SpokeTree
import SubsetFT.SpokeCount
import SubsetFT.OrdinarySpokes
import SubsetFT.IntactUnion
import SubsetFT.BypassGraph
import SubsetFT.LiteralBypass
import SubsetFT.OffPathLoss
import SubsetFT.IntactPatch
import SubsetFT.OmittedIntact
import SubsetFT.Central
import SubsetFT.CentralCount
import SubsetFT.ListLeftovers
import SubsetFT.BareFailure
import SubsetFT.ArcIdentity
import SubsetFT.HeadCount
import SubsetFT.EntryPrice
import SubsetFT.ForcedEntry
import SubsetFT.SourceCollision
import SubsetFT.ExactExpansion
import SubsetFT.ExactCompression

/- Additional source-fidelity lemmas. The frozen revision 19 files are unmodified. -/
namespace SubsetFT.Validation
open Std Scale Review Select Directed Sharp Rect Path Path.Plan Costs
variable {n L m : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G : Rel n} {w : Cost n A} {s t x y u v i j : Fin n}
variable {F : Plan n A} {h : A → Nat} {z : Option (Fin n)}
variable {D : Edges n} {l left mid right : Hit.V n}

theorem nonnegativeWalk (nn : Nonnegative G w) {a : A} (p : Walk G w s t a) : 0 ≤ a := by
  induction p with
  | nil => exact le_refl _
  | step _ e ih => exact le_trans ih (grow (nn e))

/-- Singleton case of the approved statements. Includes arbitrary nonnegative
weights and even signed acyclic instances, and any set of single failures. -/
theorem singleton (ok : Nonnegative G w ∨ Unlabelled.DAG G) (s : Fin n) (Q : Fault n → Prop) :
    ∃ H, Preserves G H w (productPairs [s] [s]) Q ∧ ∀ d, AtMost d H 0 := by
  refine ⟨fun _ _ => False,preserves_of_route (fun _ _ g => g.elim) ?_,
    fun _ => ⟨[],fun _ _ g => g.elim,Nat.le_refl _⟩⟩
  intro f _ a b e k
  simp [productPairs] at e
  obtain ⟨rfl,rfl⟩ := e
  rintro ⟨d,p,le⟩
  refine ⟨0,.nil,le_trans ?_ le⟩
  rcases ok with nn|dag
  · exact nonnegativeWalk nn (p.mono (cutSub _ _))
  cases p with
  | nil => exact le_refl _
  | step r e => exact False.elim (dag e.1 (Unlabelled.reach (r.mono (cutSub _ _))))

/-- Outside the failure subtree, the whole selected replacement prefix
already lies in the original shortest tree, even with a cyclic input. -/
theorem oldPrefix (un : Unique F.G F.w) (p : Pick (F.C x) F.w F.s u l)
    (outside : ¬ F.anc x u) :
    Pick (cut (tree F.G F.p) (.vertex x)) F.w F.s u l ∧ Pick F.G F.w F.s u l := by
  obtain ⟨d,b,r⟩ := viaBefore F.pos F.out outside p.choose_spec.2.1
  obtain ⟨k,q⟩ := walk_to_list r
  have sub : Sub (cut (tree F.G F.p) (.vertex x)) (F.C x) :=
    fun _ _ e => ⟨e.1.1,e.2⟩
  have orig : Pick F.G F.w F.s u k := ⟨d,changeGraph (fun _ _ e => e.1.1) q,b⟩
  have eq := only un (cutSub _ _) p (survive (cutSub _ _) orig (changeGraph sub q))
  rw [eq]
  exact ⟨survive (fun _ _ e => e.1.1) orig q,orig⟩

theorem prefixBound (un : Unique F.G F.w) (r : Hops F.w h)
    (p : Pick (F.C x) F.w F.s t (left ++ mid)) (preU : pre F x u)
    {d : A} (leftPath : route (cut (tree F.G F.p) (.vertex x)) F.w u F.s left d) :
    left.length ≤ level F.G F.s x := by
  obtain ⟨u',p',_⟩ := splitPick p
  have eq : u' = u := Option.some.inj ((Draw.finalVertex p'.choose_spec.1).symm.trans
    (Draw.finalVertex leftPath))
  subst u'
  have ex := (oldPrefix un p' (fun h => preU.2 (Select.antisymm F.pos preU.1 h))).2
  obtain ⟨a,q,b⟩ := ex
  have le := r.up preU.1
  rwa [Sharp.rank (r.opt b),r.len q] at le

/-- For every vertex of the partial detour, exclude the later subtree.
At any vertex outside T(x), the entire prefix through it is already paid
for by the root tree. Otherwise the vertex belongs to the desired region. -/
theorem localHead (un : Unique F.G F.w) (r : Hops F.w h)
    (yx : F.anc y x) (near : level F.G F.s x < level F.G F.s y + L)
    (far : ∀ v, z = some v → level F.G F.s y + 2*L ≤ level F.G F.s v)
    (preLen : left.length ≤ level F.G F.s x)
    (short : mid.length < L) (p : Pick (F.C x) F.w F.s t (left ++ mid ++ right))
    {a b : Hit.V n} (split : mid = a ++ i::b) :
    (∀ v, z = some v → ¬F.anc v i) ∧
    (Pick (cut (tree F.G F.p) (.vertex x)) F.w F.s i (left ++ a ++ [i]) ∨
     (F.anc x i ∧ i ∈ region F y z)) := by
  subst mid
  have e : F.s :: (left ++ (a ++ i::b) ++ right) =
      (F.s::(left ++ a)) ++ i::(b ++ right) := by simp
  obtain ⟨k,eq,_,pi,_,_⟩ := Suffix.divide p e
  have id : k = left ++ a ++ [i] := (List.cons.inj eq).2
  subst k
  have clear : ∀ v, z = some v → ¬F.anc v i := by
    intro v zv deep
    obtain ⟨d,q,_⟩ := pi
    have up := r.up deep
    obtain ⟨_,_,_,_,best⟩ := deep
    have le := (r.opt best).2 (r.lower ((list_to_walk q).mono (cutSub _ _)))
    rw [Sharp.rank (r.opt best)] at up
    rw [r.len q] at le
    have := far v zv
    simp only [List.length_append,List.length_cons,List.length_nil] at le short
    omega
  refine ⟨clear,?_⟩
  by_cases xi : F.anc x i
  · exact .inr ⟨xi,mem_region.mpr ⟨yx.trans xi,clear⟩⟩
  exact .inl (oldPrefix un pi xi).1

/-- The corrected localization is on the heads of the arcs still needed.
The whole prefix through every exterior vertex is in the old tree.
The original later-subtree exclusion holds for ALL middle vertices. -/
def Localized (F : Plan n A) (x y : Fin n) (z : Option (Fin n))
    (left mid : Hit.V n) :=
  (∀ a i b, mid = a ++ i::b →
    (∀ v, z = some v → ¬F.anc v i) ∧
    (Pick (cut (tree F.G F.p) (.vertex x)) F.w F.s i (left ++ a ++ [i]) ∨
      (F.anc x i ∧ i ∈ region F y z))) ∧
  ∀ a i j b, mid = a ++ i::j::b →
    (i,j) ∉ F.H → F.anc x j ∧ j ∈ region F y z

theorem repaired27 (un : Unique F.G F.w) (r : Hops F.w h)
    (boundary : Boundary F h x t D m) (rel : Needed F x t)
    (pick : Pick (F.C x) F.w F.s t l) (short : m < L)
    (yx : F.anc y x) (near : level F.G F.s x < level F.G F.s y + L)
    (far : ∀ v, z = some v → level F.G F.s y + 2*L ≤ level F.G F.s v) :
    ∃ u v a c left mid right,
      route (cut (tree F.G F.p) (.vertex x)) F.w u F.s left a ∧
      route (cut (tree F.G F.p) (.vertex x)) F.w t v right c ∧
      pre F x u ∧ post F x t v ∧ l = left ++ mid ++ v::right ∧ mid.length = m ∧
      ((mid = [] ∧ D = [(u,v)]) ∨
        ∃ i j q d, mid = i::q ∧ route (F.J t) F.w j i q d ∧ D = [(u,i),(j,v)]) ∧
      Localized F x y z left mid := by
  obtain ⟨u,v,a,c,P,M,R,lp,rp,preU,postV,eq,len,parts⟩ :=
    listed un r boundary rel pick
  refine ⟨u,v,a,c,P,M,R,lp,rp,preU,postV,eq,len,parts,?_⟩
  rw [eq] at pick
  have bd := prefixBound un r (by rw [List.append_assoc] at pick; exact pick :
      Pick (F.C x) F.w F.s t (P ++ (M ++ v::R))) preU lp
  have one : ∀ a i b, M = a ++ i::b →
      (∀ w, z = some w → ¬F.anc w i) ∧
      (Pick (cut (tree F.G F.p) (.vertex x)) F.w F.s i (P ++ a ++ [i]) ∨
        (F.anc x i ∧ i ∈ region F y z)) :=
    fun _ _ _ split => localHead un r yx near far bd (len.symm ▸ short) pick split
  refine ⟨one,?_⟩
  intro a i j b split missing
  have e : M = (a ++ [i]) ++ j::b := by simp [split]
  rcases (one _ _ _ e).2 with op|ok
  · have ar : Arc F.s (P ++ (a ++ [i]) ++ [j]) i j :=
      ⟨F.s::(P ++ a),[],by simp⟩
    exact False.elim (missing (F.ct _ _ (arcIn op.choose_spec.1 ar).1))
  exact ok

/-- In nonconsecutive blocks the remaining edge heads are disjoint.
The next start y' is below the first block's second marker z'. -/
theorem separated {x' y' z' : Fin n} {later : Option (Fin n)}
    {P M R N : Hit.V n} (first : Localized F x y (some z') P M)
    (second : Localized F x' y' later R N) (ordered : F.anc z' y')
    {a b c d : Hit.V n} (e : M = a ++ u::j::b) (g : N = c ++ v::j::d)
    (fresh : (v,j) ∉ F.H) : False := by
  have h := (mem_region.mp (second.2 _ _ _ _ g fresh).2).1
  have s : M = (a ++ [u]) ++ j::b := by simp [e]
  exact (first.1 _ _ _ s).1 z' rfl (ordered.trans h)

omit [Scale A] [LE A] in
theorem appendSteps {b : A} (p : route G w t s l b) (k : Hit.V n) :
    steps s (l ++ k) = steps s l ++ steps t k := by
  induction l generalizing b s with
  | nil => simp [steps,p.1]
  | cons v l ih =>
    obtain ⟨_,_,r,_⟩ := p
    rw [List.cons_append,steps,steps,ih r,List.cons_append]

theorem inSteps (e : (u,v) ∈ steps s l) : Arc s l u v := by
  induction l generalizing s with
  | nil => contradiction
  | cons v' l ih =>
    rw [steps] at e
    rcases List.mem_cons.mp e with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨[],l,rfl⟩
    obtain ⟨a,b,k⟩ := ih h
    exact ⟨s::a,b,by rw [List.cons_append,k]⟩

/-- Every arc of the entire selected replacement not already in H₀
enters the block region, including in the case of an exterior bypass. -/
theorem allCharged (un : Unique F.G F.w) (r : Hops F.w h)
    (boundary : Boundary F h x t D m) (has : D ⊆ F.H)
    (pick : Pick (F.C x) F.w F.s t l) (short : m < L)
    (yx : F.anc y x) (near : level F.G F.s x < level F.G F.s y + L)
    (far : ∀ v, z = some v → level F.G F.s y + 2*L ≤ level F.G F.s v)
    (e : Arc F.s l i j) (ne : (i,j) ∉ F.H) : j ∈ region F y z := by
  have rel : Needed F x t := by
    refine ⟨⟨_,pick.choose_spec.2.1⟩,?_⟩
    intro via
    have pick' := force un (cutSub _ _) (J := F.store x []) forget pick
      (fun _ => by
        rintro ⟨_,q,le⟩
        obtain ⟨_,a,low⟩ := via.route q F.out.1 F.ct
        exact ⟨_,a,le_trans low le⟩)
    exact ne (arcIn pick'.choose_spec.1 e).1.2
  obtain ⟨u,v,_,_,P,M,R,lp,rp,_,_,eq,_,parts,loc⟩ := repaired27 un r boundary rel
    pick short yx near far
  have mem := stepsMem e
  rw [eq,List.append_assoc,appendSteps lp] at mem
  rcases List.mem_append.mp mem with a|a
  · exact False.elim (ne (F.ct _ _ (arcIn lp (inSteps a)).1))
  have endBad (h : (i,j) ∈ steps v R) := ne (F.ct _ _ (arcIn rp (inSteps h)).1)
  rcases parts with ⟨rfl,rfl⟩|⟨o,k,q,d,rfl,path,rfl⟩
  · rw [List.nil_append,steps] at a
    exact False.elim ((List.mem_cons.mp a).elim
      (fun he => ne (has (by rw [he]; simp))) endBad)
  rw [List.cons_append,steps,appendSteps path,steps] at a
  rcases List.mem_cons.mp a with he|a
  · exact False.elim (ne (has (by rw [he]; simp)))
  rcases List.mem_append.mp a with a|a
  · obtain ⟨b,c,split⟩ := inSteps a
    exact (loc.2 b i j c split ne).2
  exact False.elim ((List.mem_cons.mp a).elim
    (fun he => ne (has (by rw [he]; simp))) endBad)

/-- The exact bound of paper28 is retained with an additional guarantee.
Every extra arc belongs to G, is new, and has its head inside the region. -/
theorem localCompletion {B : Table n} {S X : Hit.V n} (un : Unique F.G F.w)
    (r : Hops F.w h) (ok : Correct F h S B) (nd : S.Nodup) (nx : X.Nodup)
    (chain : Chain F X) (size : X.length ≤ L)
    (hx : ∀ x ∈ X, F.anc y x ∧ level F.G F.s x < level F.G F.s y + L)
    (far : ∀ v, z = some v → level F.G F.s y + 2*L ≤ level F.G F.s v) :
    ∃ Z : Edges n, Z.length^4 ≤ 75^4*(region F y z).length^4*S.length^3*L^2 ∧
      (∀ e ∈ Z, F.G e.1 e.2 ∧ e ∉ F.H ∧ e.2 ∈ region F y z) ∧
      ∀ x ∈ X, ∀ t ∈ S, (B x t).2 < L →
        Supports F.G (unit n) F.s t (.vertex x) (Z ++ F.H) ∧
        ∀ l, Pick (F.C x) F.w F.s t l → Pick (F.store x Z) F.w F.s t l := by
  classical
  obtain ⟨Z,b,works⟩ := paper28 un r ok nd nx chain size hx far
  let good := fun e : Fin n × Fin n => F.G e.1 e.2 ∧ e ∉ F.H ∧ e.2 ∈ region F y z
  let Z' := Z.filter fun e => decide (good e)
  refine ⟨Z',Nat.le_trans (Nat.pow_le_pow_left (List.length_filter_le _ _) 4) b,?_,?_⟩
  · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  intro x xm t tm sh
  have has : (B x t).1 ⊆ F.H := by
    rw [ok.1]
    intro e he
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(x,t),cross_mem.mpr ⟨List.mem_finRange _,tm⟩,he⟩)
  have keepAll : ∀ l, Pick (F.C x) F.w F.s t l → Pick (F.store x Z') F.w F.s t l := by
    intro l pick
    have stored := (works _ xm _ tm sh).2 _ pick
    apply survive forget pick
    apply routeOn pick.choose_spec.1
    intro i j ar
    obtain ⟨⟨g,mem⟩,live⟩ := arcIn stored.choose_spec.1 ar
    refine ⟨⟨g,?_⟩,live⟩
    by_cases old : (i,j) ∈ F.H
    · exact List.mem_append_right _ old
    have reg := allCharged un r (ok.2 x t tm) has pick sh (hx _ xm).1 (hx _ xm).2 far ar old
    exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨(List.mem_append.mp mem).resolve_right old,decide_eq_true (show good (i,j) from ⟨g,old,reg⟩)⟩)
  refine ⟨?_,keepAll⟩
  rintro _ ⟨_,q,le⟩
  obtain ⟨_,p,eq⟩ := r.lift q
  obtain ⟨l,pick⟩ := existsPick (G:=F.C x) (fun _ _ e => F.pos e.1) p
  have stored := keepAll l pick
  have q' : route (F.store x Z') F.w t F.s l pick.choose :=
    routeOn pick.choose_spec.1 (fun _ _ ar => arcIn stored.choose_spec.1 ar)
  rw [← eq] at le
  exact ⟨_,r.lower (list_to_walk q'), Nat.le_trans (r.mono (pick.choose_spec.2.2 p)) le⟩

end SubsetFT.Validation
