import VFTEmulators.FloodTriples
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}

theorem countSides {P : I c → Prop} {b : I c → V} (inj : Function.Injective b)
    (nbad : 4*(univ.filter fun i => ¬P i).card ≤ D) (drop : Finset V)
    (ndrop : 4*drop.card ≤ D) : D ≤ 2*((univ.filter P).image b \ drop).card := by
  have h := card_filter_add_card_filter_not (s := univ) P
  have eq : (univ : Finset (I c)).card = D := by simp [I,Spec.d]
  have g := le_card_sdiff drop ((univ.filter P).image b)
  rw [card_image_of_injective _ inj] at g
  omega
variable (o : Room c) (ok : Calm R)
include o ok
theorem endTriple (xn : cleanX R n) (yi : cleanY R i) :
    Reject.triple (view R) (x n) u v (y i) := by
  have x1 := xArm o ok n u (by simp [tag]) xn
  have y1 := few yi
  have last := terminal o ok
  refine ⟨inSpan x1 (by simp [tag]),inSpan last (by simp [tag]),
    (inSpan y1 (by simp [tag])).rev,sooner (by change 6 < 10;decide),
    sooner (by change 9 < 10;decide),?_,?_⟩
  · simp [view]
  intro e1 h
  change Disjoint {x n,u,v,y i} (chosen R e1)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rw [preferred x1 rfl]
    simp only [disjoint_insert_left,disjoint_singleton_left]
    refine ⟨x1.2.1,x1.2.2.1,?_,?_⟩
    · intro g
      rcases avoidX xn g with z1|⟨m,yes,z1,z2⟩
      · simp [tag] at z1
      cases m <;> simp [tag] at z1 z2
      rcases yes with y2|y2 <;> exact ok.off _ (mem_union_left _ (by
        simp [Reject.shortWords,X,two,revQ])) y2
    intro g
    rcases avoidX xn g with z1|⟨m,_,z1,z2⟩
    · simp [tag] at z1
    cases m <;> simp [tag] at z1 z2
  · rw [preferred last rfl]
    simp [cut,Ws,As]
  rw [Sym2.eq_swap (a := v),preferred y1 rfl]
  simp [stem,Ay,Ty]

def Ai : V → Finset V
  | y i => Ay i
  | _ => ∅

theorem goodBlocks : Reject.blocks (view R) (X c) (Y c) (Ws c) Ai u v D (c.p*c.h) := by
  let X₀ := (univ.filter (cleanX R)).image x \ excluded R
  let Y₀ := (univ.filter (cleanY R)).image y \ excluded R
  have h1 : X₀ ⊆ X c := sdiff_subset.trans (image_mono _ (subset_univ _))
  have h2 : Y₀ ⊆ Y c := sdiff_subset.trans (image_mono _ (subset_univ _))
  have ex := exclude o ok
  refine ⟨rfl,X₀,h1,Y₀,h2,countSides (by intro i j h;simpa using h) ok.nx _ ex,
    countSides (by intro i j h;simpa using h) ok.ny _ ex,?_,?_,?_,?_⟩
  · intro b g
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h2 g)
    simp [Ai,Ws,Ay,disjoint_left]
  · intro b g
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h2 g)
    simp [Ai]
  all_goals
    intro b hb e he
    obtain ⟨hb,outX⟩ := mem_sdiff.mp hb
    obtain ⟨he,outY⟩ := mem_sdiff.mp he
    obtain ⟨n,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hy,rfl⟩ := mem_image.mp he
  · intro m h g h1
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    change g ∈ Ay i at h1
    obtain ⟨l,_,rfl⟩ := mem_image.mp h1
    exact ⟨beforeTriple o ok (mem_filter.mp hx).2 (mem_filter.mp hy).2 rfl outX outY k,
      sooner (by change 2 < 10;decide)⟩
  exact endTriple o ok (mem_filter.mp hx).2 (mem_filter.mp hy).2

end
end VFTEmulators.Overflow
