import VFTEmulators.CounterTrace
namespace VFTEmulators.Selective
open Finset Live Length VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (t : Length.Tape V d k) (i : Fin k)
local notation "S" => span X f b hd t
abbrev Target (V : Type) := Sym2 V × Finset (V × V)
def check (Z : Target V) (a : Sym2 V) (x y : V) := X.rank a < X.rank Z.1 ∧ (x,y) ∈ Z.2
def active (Z : Target V) :=
  Z.1 ∈ S ∧ ∀ p ∈ Z.2, p.1 ≠ p.2 ∧ s(p.1,p.2) ∉ (Length.pre X f b hd t Z.1).2
def count (Z : Target V) :=
  ∑ p ∈ Z.2, (localWords (Length.pre X f b hd t Z.1).1 b i.val p).card
def issued (Z : Target V) := offer X f k b (full hd t) (t i) (check X Z)

theorem live (D : View B S k) (real : Realizes X f b hd t D) (τ : ℕ)
    {e : Sym2 B} (m : e ∈ D.G) :
    active X f b hd t (projectEdge D.π e,psi D τ i.val e) := by
  refine ⟨D.inc _ m,?_⟩
  intro uv mem
  obtain ⟨_,p,hp⟩ := mem_filter.mp mem
  rw [Chrono.fresh,now D τ m] at hp
  obtain ⟨_,sal,ep,top⟩ := mem_filter.mp hp
  let H := fun a => (Length.pre X f b hd t (projectEdge D.π a)).2
  have r := liftRecord real
  have thin : GreedyRecord D.G D.π D.rank D.F f (i.val+1) X.G X.W H := by
    refine ⟨?_,r.input_edge,r.earlier⟩
    intro a g
    obtain ⟨s,x,y,z⟩ := r.witness a g
    exact ⟨s,x,y,lt_of_le_of_lt (mul_le_mul' (Nat.cast_le.mpr (by omega)) le_rfl) z⟩
  obtain ⟨l,q,rfl⟩ := List.append_of_mem top.1
  have cand : Candidate D.G D.π D.rank D.F (i.val+1) (l ++ e::q) := ⟨_,sal,.root⟩
  obtain ⟨ne,h⟩ := useful_iff.mp (candidate_useful thin D.inj cand top.2 ep)
  refine ⟨ne,fun link => ?_⟩
  change s(uv.1,uv.2) ∈ H e at link
  rw [insert_eq_of_mem link] at h
  exact (thin.witness e m).2.2.2.not_ge h

theorem debit (Z : Target V) (ok : active X f b hd t Z) :
    count X f b hd t i Z ≤ (issued X f b hd t i Z).card := by
  let W := localWords (Length.pre X f b hd t Z.1).1 b i.val
  have aux : ∀ z ∈ Z.2.sigma W, ∃ a, (a,z.2) ∈ issued X f b hd t i Z := by
    rintro ⟨uv,p⟩ m
    obtain ⟨a,c⟩ := mem_sigma.mp m
    obtain ⟨r,g,lt,done⟩ := once X f b hd t i ok.1 c
    have ins := Length.input X f b hd t g
    have yes := (viewAt X f b hd t ins).2.mp g
    refine ⟨r,?_⟩
    simp only [issued,offer,mem_filter,mem_univ,true_and,demand,Length.before,move,restore hd]
    exact ⟨ins,yes,uv.1,uv.2,(ok.2 uv a).1,done,lt,a⟩
  unfold count
  rw [← card_sigma]
  by_cases ne : (Z.2.sigma W).Nonempty
  case neg => change (Z.2.sigma W).card ≤ _;rw [not_nonempty_iff_eq_empty.mp ne];simp
  let : Nonempty (Sym2 V) := ⟨Z.1⟩
  choose! a ha using aux
  refine card_le_card_of_injOn (fun z => (a z,z.2)) ha ?_
  rintro ⟨⟨x,y⟩,p⟩ m ⟨⟨u,v⟩,q⟩ n eq
  obtain rfl : p = q := congrArg Prod.snd eq
  obtain ⟨_,h,l,_⟩ := mem_filter.mp (mem_sigma.mp m).2
  obtain ⟨_,g,r,_⟩ := mem_filter.mp (mem_sigma.mp n).2
  have xeq : x = u := Option.some.inj (h.symm.trans g)
  have yeq : y = v := Option.some.inj (l.symm.trans r)
  subst u v
  rfl

theorem no_hit (Z : Target V) (ok : active X f b hd t Z) :
    ∀ u ∈ issued X f b hd t i Z, (t i u).val ≠ 0 := by
  intro u hu hit
  obtain ⟨_,_,yes,x,y,ne,m,lt,a⟩ := mem_filter.mp hu
  have old := carry X f k b (full hd t) (t i) (Length.input X f b hd t ok.1) u lt yes ne m hit
  unfold Length.before move at old
  rw [restore hd] at old
  exact (ok.2 (x,y) a).2 old
end
end VFTEmulators.Selective
