import VFTEmulators.ShortLedger
namespace VFTEmulators.Selective
open Finset Live Length VFTEmulators.Inter Chrono
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {h g H : List (Sym2 V)} {l : List V} {b : ℕ}

theorem edges_in (c : l.IsChain (Adj h.toFinset)) :
    ∀ a ∈ chainEdges l, a ∈ h := by
  induction l with
  | nil => simp [chainEdges]
  | cons x l ih =>
    cases l with
    | nil => simp [chainEdges]
    | cons y l =>
      obtain ⟨a,r⟩ := List.isChain_cons_cons.mp c
      intro e m
      rcases List.mem_cons.mp (show e ∈ s(x,y)::chainEdges (y::l) from m) with rfl|t
      · exact List.mem_toFinset.mp a.2
      exact ih r _ t

theorem restoreLocal (pr : h <+: H) (pg : g <+: H)
    (old : ∀ a ∈ chainEdges l, a ∈ h) (curr : ∀ a ∈ chainEdges l, a ∈ g)
    (loc : localAt b h l) : localAt b g l := by
  induction l with
  | nil =>
    intro a c i j k eq
    have q := congrArg List.length eq;simp at q
  | cons x l ih =>
    cases l with
    | nil =>
      intro a c i j k eq
      have q := congrArg List.length eq;simp at q;omega
    | cons y l =>
      have tail : ∀ a ∈ chainEdges (y::l), a ∈ chainEdges (x::y::l) :=
        fun _ h => List.mem_cons_of_mem _ h
      have next := ih (fun a m => old _ (tail a m)) (fun a m => curr _ (tail a m))
        (fun a c i j k eq => loc (x::a) c i j k (congrArg (List.cons x) eq))
      intro a c i j k eq
      cases a with
      | cons => exact next _ _ _ _ _ (List.cons.inj eq).2
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        have e1 : s(x,y) ∈ chainEdges (x::y::k::c) := List.mem_cons_self
        have e2 : s(y,k) ∈ chainEdges (x::y::k::c) := tail _ List.mem_cons_self
        rw [← bucket_stable pg (curr _ e1) (by simp),← bucket_stable pg (curr _ e2) (by simp),
          bucket_stable pr (old _ e1) (by simp),bucket_stable pr (old _ e2) (by simp)]
        exact loc [] c x y k rfl

variable [Fintype V] {k d : ℕ} (X : Input V) (f b : ℕ) (hd : 0 < d)
  (t : Length.Tape V d k) {e : Sym2 V} (i : Fin k)
local notation "h₀" => Prod.fst (Length.pre X f b hd t e)
local notation "S" => span X f b hd t

theorem once (ins : e ∈ S) {uv : V × V} {z : List.Vector V (i.val+2)}
    (old : z ∈ localWords h₀ b i.val uv) :
    ∃ a ∈ S, X.rank a < X.rank e ∧ completed b k (post X f b hd t a) a z.toList uv.1 uv.2 := by
  obtain ⟨_,head,last,c,loc⟩ := mem_filter.mp old
  have past := edges_in c
  have inside := Length.input X f b hd t ins
  have early (a) (m : a ∈ chainEdges z.toList) :=
    ((viewAt X f b hd t inside).1 a).mp (List.mem_toFinset.mpr (past a m))
  have ne : (chainEdges z.toList).toFinset.Nonempty := by
    obtain ⟨l,len⟩ := z
    cases l with
    | nil => simp at len
    | cons x l =>
      cases l with
      | nil => simp at len
      | cons y l => exact ⟨s(x,y),List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨a,m,top⟩ := exists_max_image _ X.rank ne
  have mem := List.mem_toFinset.mp m
  obtain ⟨sa,lt⟩ := early a mem
  have curr (r) (g : r ∈ chainEdges z.toList) : r ∈ post X f b hd t a := by
    have sr := (early r g).1
    rw [post,List.mem_append]
    rcases (top r (List.mem_toFinset.mpr g)).eq_or_lt with eq|l
    · exact .inr (List.mem_singleton.mpr (Length.inj X f b hd t sr sa eq))
    exact .inl (List.mem_toFinset.mp (((viewAt X f b hd t (Length.input X f b hd t sa)).1 r).mpr ⟨sr,l⟩))
  refine ⟨a,sa,lt,head,last,?_,mem,chain curr ?_,?_⟩
  · rw [List.Vector.toList_length];omega
  · intro x g
    exact X.simple _ _ (Length.input X f b hd t (early _ g).1) rfl
  exact restoreLocal ((List.prefix_append ..).trans (post_prefix X f b hd t ins))
    (post_prefix X f b hd t sa) past curr loc
end
end VFTEmulators.Selective
