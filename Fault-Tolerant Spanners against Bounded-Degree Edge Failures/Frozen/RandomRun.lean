prelude
import RandomStage
namespace Lottery
open JointCover Fabric Host SparseHost Bounds Pad Paper Grid Uniform Corrected Rounding ExactOrder

variable {V E I X Y : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input : List E} {vs : List V} {f u s L J a k : Nat}
  {offset : Nat → Nat} {threshold limit : Nat → Nat → Nat}
  {seeds : List I} {d : I} {law : List (List E)}

/-- Integer form of probability of failure at most 1/N. -/
def safe (xs : List X) (good : X → Prop) (N : Nat) :=
  0 < xs.length ∧ Sample.count xs (fun x => ¬ good x)*N ≤ xs.length

theorem safe.map {xs : List X} {good : X → Prop} {ok : Y → Prop} {N : Nat}
    {g : X → Y} (h : safe xs good N) (imply : ∀ x, good x → ok (g x)) :
    safe (xs.map g) ok N := by
  rw [safe,List.length_map]
  refine ⟨h.1,Nat.le_trans (Nat.mul_le_mul_right _ ?_) h.2⟩
  rw [Sample.count,mapMass,Sample.count]
  apply mono
  intro x _
  by_cases hx : good x
  · simp [hx,imply x hx]
  · by_cases hy : ok (g x) <;> simp [hx,hy]

theorem mixture {ls : List (List X)} {good : X → Prop} {N : Nat}
    (hp : 0 < ls.length) (hs : ∀ l ∈ ls, safe l good N) :
    safe (ls.flatMap id) good N := by
  rw [safe,Sample.count,mjoin,← mscale,List.length_flatMap]
  change 0 < mass ls List.length ∧ _ ≤ mass ls List.length
  obtain ⟨l,hl⟩ := List.exists_mem_of_length_pos hp
  exact ⟨Nat.lt_of_lt_of_le (hs l hl).1 (summand hl _),mono (fun l h => (hs l h).2)⟩

def procedure (phys : E → V × V) (input : List E) (vs : List V) (f s L : Nat)
    (d : I) (seeds : List I) (law : List (List E)) :=
  (skip vs.length f s L ∧ law = [input]) ∨
    ∃ u, chosen vs.length f s L u ∧
      ∃ w : Stage phys input vs f (base vs.length u) u,
        ∃ paths, feasible w seeds paths ∧ law = (draw d seeds (jobs w)).map (output w paths)

theorem possible (phys : E → V × V) (input : List E) (f s L : Nat) (d : I)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hp : 0 < seeds.length) :
    ∃ law, procedure phys input vs f s L d seeds law := by
  obtain ⟨H,r⟩ := run_exists phys input f s L hv hn
  rcases r with ⟨h,_⟩|⟨u,ch,w,_⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  obtain ⟨paths,h⟩ := available w hp
  exact ⟨_,.inr ⟨u,ch,w,paths,h,rfl⟩⟩

def targetBound (phys : E → V × V) (input : List E) (n f s ell J a k : Nat) (H : List E) :=
  H.Nodup ∧ FaultSpanner phys input H f ell ∧
    ∃ y, y^s ≤ 1024^s*n^(22+2050*k) ∧ H.length ≤ J*f*n*y*(n.log2+101)^((a+1)*2050+10)

theorem run (scheme : Schedule offset threshold limit J a k)
    (p : procedure phys input vs f s (effective vs.length (offset s) (threshold vs.length s))
      d seeds law)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup) (inj : ∀ e e', phys e = phys e' → e = e')
    (hs : 0 < s) (hf : 0 < f) :
    safe law (targetBound phys input vs.length f s (limit vs.length s) (coefficient J) a k)
      (vs.length^6) := by
  rcases p with ⟨skip',rfl⟩|⟨u,ch,w,paths,opt,rfl⟩
  · have h : targetBound phys input vs.length f s (limit vs.length s) (coefficient J) a k input :=
      achieved scheme (.inl ⟨skip',rfl⟩) hv nd inj hs hf
    simp [safe,Sample.count,h]
  obtain ⟨hfn,ht,hu,hsu,hcap,stop⟩ := ch
  have hn := cap_pos hcap
  have law' := stage w d opt hv nd inj hu hf hn
  have pre : safe (draw d seeds (jobs w)) (fun t => result phys input (output w paths t) f
      ((outL u)^(40*u+2)) (sparsity vs.length f (base vs.length u) u)) (vs.length^6) :=
    ⟨by rw [length_draw]; exact Nat.pow_pos opt.1.positive,law'⟩
  apply pre.map
  intro t h
  have ho : offset s ≤ vs.length := by
    apply Nat.le_of_not_gt
    intro h'
    have h := threshold_skip (s := s) (f := f) (threshold := threshold vs.length s)
      h'
    rcases h with h|h|h
    · omega
    · omega
    · exact h (fits_mono hu hcap)
  have hi := specialize (scheme.rigid _ _ hn hs ho)
  have hc := hcap
  simp only [effective,Nat.not_lt_of_ge ho,↓reduceIte] at hc
  have hb := pointwise_stretch hn hu (cap_digits rfl hc) hsu hc hi
  refine ⟨h.1,⟨h.2.1.1,?_⟩,?_⟩
  · intro F nf df x y r pr
    exact enlarge (fun _ h => h) (Nat.mul_le_mul_left r hb) (h.2.1.2 F nf df x y r pr)
  · obtain ⟨b,hb,hcost⟩ := chosen.cost ⟨hfn,ht,hu,hsu,hcap,stop⟩ hf
    obtain ⟨x,hx,hp,hl⟩ := scheme.envelope _ _ hn hs
    obtain ⟨y,hy,hy'⟩ := absorb (p := vs.length.log2+1) (f := f) hx hp hl hb
    exact ⟨y,hy,Nat.le_trans h.2.2 (Nat.le_trans hcost hy')⟩
end Lottery

namespace Lottery
open JointCover Host Corrected ExactOrder
variable {V E I : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input : List E} {vs : List V} {f s L J a k : Nat}
  {offset : Nat → Nat} {threshold limit : Nat → Nat → Nat}
  {seeds : List I} {d : I} {law : List (List E)}

def peeled (phys : E → V × V) (input : List E) (vs : List V) (f s L : Nat)
    (d : I) (seeds : List I) (law : List (List E)) :=
  let p := MinDegree.run phys (f*factor vs.length s) vs.length vs input
  ∃ ls, procedure phys p.remaining vs f s L d seeds ls ∧ law = ls.map (unite input p.removed)

theorem exists_peeled (phys : E → V × V) (input : List E) (f s L : Nat) (d : I)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hp : 0 < seeds.length) :
    ∃ law, peeled phys input vs f s L d seeds law := by
  let p := MinDegree.run phys (f*factor vs.length s) vs.length vs input
  obtain ⟨ls,h⟩ := possible phys p.remaining f s L d hv hn hp
  exact ⟨_,ls,h,rfl⟩

theorem corrected_5_3 (scheme : Schedule offset threshold limit J a k)
    (p : peeled phys input vs f s (effective vs.length (offset s) (threshold vs.length s))
      d seeds law)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup) (inj : ∀ e e', phys e = phys e' → e = e')
    (hs : 0 < s) (hf : 0 < f) :
    safe law (targetBound phys input vs.length f s (limit vs.length s) (coefficient J+1) a k)
      (vs.length^6) := by
  have peel := MinDegree.lemma_4_4 phys input hv (f*factor vs.length s)
  obtain ⟨ls,h,rfl⟩ := p
  apply (run scheme h hv (peel.edges.nodup nd) inj hs hf).map
  rintro H ⟨_,sp,b,hb,hcost⟩
  obtain ⟨hd,hsp,hc⟩ := join_output peel.split nd sp (scheme.positive _ _ hs)
  obtain ⟨y,hy,hz⟩ := combine_cost hs hb peel.bill hcost
  exact ⟨hd,hsp,y,hy,Nat.le_trans hc hz⟩
end Lottery
