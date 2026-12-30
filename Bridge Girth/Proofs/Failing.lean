import MergeRoad
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


def leftOver (E : Edge P V) (b : List P) := restrict E (fun q _ => q ∉ b)
def Bad (E : Edge P V) (A : P → P → Prop) (b : List P) (r : P) :=
  ∃ x y, leftOver E b r x y ∧ Prior (leftOver E b) A r x y

theorem earlierBad (a : Bad E A (l++b) r) : Bad E A b r := by
  obtain ⟨u,v,e,t⟩ := a
  have up : ∀ ⦃q x y⦄, leftOver E (l++b) q x y → leftOver E b q x y :=
    fun _ _ _ h => ⟨h.1,fun m => h.2.1 (List.mem_append.mpr (.inr m)),
      fun m => h.2.1 (List.mem_append.mpr (.inr m))⟩
  refine ⟨_,_,up e,?_⟩
  clear e
  induction t with
  | same => exact .same
  | step _ pr g ih => exact .step ih pr (up g)

theorem toRoad (f : V → V) (a : Prior (leftOver E b) A r x y) :
    ∃ i d, Road E f i d x y ∧ ∀ q ∈ i, q ∉ b ∧ A q r := by
  induction a with
  | same => exact ⟨[],[],.stay rfl,by simp⟩
  | @step q y z _ pr e ih =>
    obtain ⟨i,d,g,w⟩ := ih
    refine ⟨_,_,g.plus (.go rfl e.1 (.stay rfl)),?_⟩
    intro a m
    rcases List.mem_append.mp m with m|m
    · exact w a m
    rw [List.mem_singleton.mp m]; exact ⟨e.2.1,pr⟩

theorem earliest (D : Data E s ps vs) (o : Strict A) (fail : ¬ Separated (leftOver E b) A) :
    ∃ r, Bad E A b r ∧ ∀ q, Bad E A b q → q=r ∨ A r q := by
  let list := select ps (Bad E A b)
  have mem : ∀ r, Bad E A b r → r ∈ list := by
    intro q h
    refine sel.mpr ⟨?_,h⟩
    obtain ⟨x,y,e,_⟩ := h
    exact D.row _ (D.sys.support e.1).1
  have small : ∀ (t : List P), t≠[] → ∃ r ∈ t, ∀ q ∈ t, q=r ∨ A r q := by
    intro t
    induction t with
    | nil => simp
    | cons a l ih =>
      intro _
      by_cases z : l=[]
      · exact ⟨a,by simp,by simp [z]⟩
      obtain ⟨q,h,ok⟩ := ih z
      by_cases le : a=q ∨ A q a
      · exact ⟨q,List.mem_cons_of_mem _ h,fun i m => (List.mem_cons.mp m).elim
          (fun e => e.symm ▸ le) (ok i)⟩
      have e := (o.total a q (fun eq => le (.inl eq))).resolve_right (fun g => le (.inr g))
      refine ⟨a,by simp,?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact .inl rfl
      exact .inr ((ok i m).elim (fun h => h.symm ▸ e) (o.trans _ _ _ e))
  obtain ⟨r,h,u⟩ := small list (by
    intro z; apply fail; intro r x y e a
    have p := mem r ⟨_,_,e,a⟩
    rw [z] at p; contradiction)
  exact ⟨r,(sel.mp h).2,fun q m => u q (mem _ m)⟩

end Bridge.Clean.Hop.Core
