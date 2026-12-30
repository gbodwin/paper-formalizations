import StrongRecord
set_option autoImplicit false
namespace Bridge.Clean.Strong
open Hop
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {B : P × Nat → P × Nat → Prop}
    {s : Rows P V} {ps : List P} {vs : List V} {T : Nat} {r : P}

/-- Test ordered bridges only when every arc fragment has a strictly
earlier original tag than the river. Projection of edges is sufficient. -/
def TaggedFreeAt (E : Edge P V) (A : P → P → Prop) (r : P) :=
  ∀ {Q W : Type} {F : Edge Q W} {C : Q → Q → Prop} {f : Q → P} {g : W → V},
    Strict C → (∀ ⦃q x y⦄, F q x y → E (f q) (g x) (g y)) → ∀ {t m u a},
      f t = r → Witness F C t m u a → (∀ i, i<m → A (f (a i)) r) → False

theorem taggedIff (o : Orders E) (ord : Strict A) :
    TaggedFreeAt E A r ↔ Blocked E A r := by
  constructor
  · intro test x y edge old
    obtain ⟨_,_,_,w⟩ := walkOfPrior o ord edge old
    obtain ⟨_,_,_,b,mn⟩ := shortestAt w
    exact test (f:=Prod.fst) (g:=id) ord.lift (pieceRefinement o b mn).maps
      rfl (pieceWitness o b mn) (fun i h => (b.prior i h).1)
  intro safe Q W F C f g _ maps t m u a eq w early
  subst r
  have z : Walk E A (f t) m (g ∘ u) (f ∘ a) :=
    ⟨w.pos,maps w.river,fun i h => maps (w.step i h),early,
      fun i h e => ord.irr (f t) ((show f (a i)=f t from e) ▸ early i h)⟩
  exact fromWalk z safe

theorem sameTests (o : Orders E) (ord : Strict A) :
    TaggedFreeAt E A r ↔ SplitFreeAt E A r :=
  (taggedIff o ord).trans (splitAt o ord).symm

/-- The cleaned system lives on finite active sets of tagged paths and nodes.
Its path order at a tagged label is restricted from the original path. -/
def Cleaned (s : Rows P V) (E : Edge P V) (B : P × Nat → P × Nat → Prop) (p n T : Nat) : Prop :=
  ∃ (u : Expanded P V) (qs : List (P × Nat)) (ws : List (V × Nat)),
    Data (induced E u) u qs ws ∧ Separated (induced E u) B ∧
    u.length ≤ T ∧ T ≤ 16 * u.length ∧
    Regular u Prod.fst qs p T ∧ Regular u Prod.snd ws n T ∧
    (∀ z ∈ u, (z.1.1,z.2.1) ∈ s) ∧
    (∀ a ∈ u, ∀ b ∈ u, a.1.1 = b.1.1 → a.2.1 = b.2.1 → a = b)

theorem solve (d : Data E s ps vs) (posT : 0 < T) (le : s.length ≤ T)
    (half : T ≤ 2*s.length) (ord : Respect A B)
    (safe : ∀ {F : Edge (P × Nat) (V × Nat)}, Refinement E A F B Prod.fst Prod.fst → Orders F → Separated F B) :
    Cleaned s E B ps.length vs.length T := by
  have pos : 0 < s.length := by omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp pos)
  have py := List.length_pos_of_mem (d.row x hx)
  have pz := List.length_pos_of_mem (d.col x hx)
  obtain ⟨rank,inj⟩ := ranking ps
  obtain ⟨t,l,r,ts,frac,L,R⟩ := both d.nd d.labels d.vertices py pz d.row d.col
    (rowSide d.sys) (colSide rank inj d.row) le half
  let f := tag s Prod.fst (along E) (width T ps.length)
  let g := tag s Prod.snd (across rank) (width T vs.length)
  have h : Lifted f g := ⟨fun _ => rfl,fun _ => rfl⟩
  let u := t.map (pair f g)
  have len : u.length = t.length := List.length_map _
  have el : Eligible u Prod.fst l ps.length T := Eligible.map L
  have er : Eligible u Prod.snd r vs.length T := Eligible.map R
  have bound : T ≤ 16*u.length := len.symm ▸ frac
  refine ⟨u,l,r,⟨h.system d.sys ts,mapDistinct (ts.nodup d.nd) (fun a _ b _ => h.inject a b),
    el.nd,er.nd,el.cover,er.cover⟩,?_,?_,bound,el.regular posT bound,er.regular posT bound,?_,?_⟩
  · exact safe (liftRef d.sys ts _ h.col ord) (h.system d.sys ts).orders
  · rw [len]; exact Nat.le_trans ts.length_le le
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ts.subset ha
  · intro a ha b hb eq1 eq2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact congrArg (pair f g) (Prod.ext eq1 eq2)

theorem regularize (d : Data E s ps vs) (pos : 0 < s.length)
    (o : Strict A) (safe : ∀ r, TaggedFreeAt E A r) :
    Cleaned s E (ordered A) ps.length vs.length s.length :=
  solve d pos (Nat.le_refl _) (by omega) (respects A)
    (fun ref of' => inherited d.sys.orders o.lift ref of'
      ((splitIff d.sys.orders o).mp (fun r => (sameTests d.sys.orders o).mp (safe r))))
end Bridge.Clean.Strong
