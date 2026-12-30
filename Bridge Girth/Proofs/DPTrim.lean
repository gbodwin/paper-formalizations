import DPPrune
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

def Stable (C : Costs V) (G : List (V × V)) :=
  ∀ ⦃x l⦄, Path G x x l → C.le [] l

theorem stablePrices (s : Scale R) (f : V × V → R)
    (nn : ∀ e∈G, s.le s.zero (f e)) : Stable (prices s f) G := by
  have all : ∀ ⦃x y l⦄, Path G x y l → s.le s.zero (cost s f l) := by
    intro x y l h
    induction h with
    | nil => exact s.refl _
    | @step x y z m a _ ih =>
      have b := (s.postAdd (cost s f m) _ _).mpr (nn _ a)
      rw [s.left] at b
      exact s.trans ih b
  exact fun _ _ h => all h

theorem Path.trim (p : Path G x y l) (h : Stable C G) :
    ∃ m, Path G x y m ∧ m.Nodup ∧ C.le m l := by
  induction p with
  | nil => exact ⟨_,.nil _,by simp,C.refl _⟩
  | @step x y z l a _ ih =>
    obtain ⟨m,b,d,r⟩ := ih
    have t : C.le ((x,y)::m) ((x,y)::l) := by
      simpa using (C.wrap m l [(x,y)] []).mpr r
    by_cases i : (x,y)∈m
    · obtain ⟨u,v,rfl,j,k⟩ := b.fromEdge i
      have g := (C.wrap [] ((x,y)::u) [] ((x,y)::v)).mpr (h (.step a j))
      exact ⟨_,k,(List.nodup_append.mp d).2.1,C.trans (by simpa using g) t⟩
    exact ⟨_,.step a b,List.nodup_cons.mpr ⟨i,d⟩,t⟩

def words (G : List (V × V)) : Nat → List (List (V × V))
  | 0 => [[]]
  | i+1 => [] :: G.flatMap (fun e => (words G i).map (List.cons e))

theorem inWords (h : l ⊆ G) (s : l.length ≤ n) : l ∈ words G n := by
  induction n generalizing l with
  | zero =>
    have e : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons e l =>
      obtain ⟨i,j⟩ := List.cons_subset.mp h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨e,i,List.mem_map.mpr ⟨l,ih j (Nat.le_of_succ_le_succ s),rfl⟩⟩)

theorem cheap (C : Costs V) (L : List (List (V × V))) (h : l∈L) :
    ∃ m∈L, ∀ u∈L, C.le m u := by
  induction L generalizing l with
  | nil => contradiction
  | cons e t ih =>
    by_cases g : ∃ v, v∈t
    · obtain ⟨v,i⟩ := g
      obtain ⟨u,j,k⟩ := ih i
      rcases C.total e u with a|a
      · refine ⟨e,by simp,fun w b => ?_⟩
        rcases List.mem_cons.mp b with rfl|m
        · exact C.refl _
        exact C.trans a (k _ m)
      refine ⟨u,List.mem_cons_of_mem _ j,fun w b => ?_⟩
      rcases List.mem_cons.mp b with rfl|m
      · exact a
      exact k _ m
    refine ⟨e,by simp,fun w b => ?_⟩
    have eq := (List.mem_cons.mp b).resolve_right (fun i => g ⟨_,i⟩)
    rw [eq];exact C.refl _

theorem Stable.attain (h : Stable C G) (a : Path G x y l) : ∃ m, Min C G x y m := by
  let L := select (words G G.length) (Path G x y)
  have w : ∀ u, Path G x y u → ∃ v∈L, C.le v u := by
    intro u p
    obtain ⟨v,q,i,j⟩ := p.trim h
    exact ⟨v,sel.mpr ⟨inWords q.subset (i.length_le_of_subset q.subset),q⟩,j⟩
  obtain ⟨_,i,_⟩ := w _ a
  obtain ⟨m,j,k⟩ := cheap C L i
  refine ⟨m,(sel.mp j).2,fun u q => ?_⟩
  obtain ⟨_,a,b⟩ := w _ q
  exact C.trans (k _ a) b

end Bridge.Clean.Distance
