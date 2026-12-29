import WeightedAdditive.Twins
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "G" => graph m d k
local notation "H" => kept m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

def choices : U → Finset U
  | a => insert s (insert l (univ.image c))
  | b => insert t (insert r (univ.image e))
  | z _ => insert l (insert r (univ.image g))
  | h i => {v i,g i}
  | x i _ => {v i,c i,e i}
  | sl _ => {s}
  | tl _ => {t}
  | _ => ∅

theorem few (u : U) : #(choices u) ≤ m+3 := by
  have base (x y : U) (f : I → U) : #(insert x (insert y (univ.image f))) ≤ m+3 := by
    have h := card_image_le (s := univ) (f := f)
    simp only [card_univ,Fintype.card_fin] at h
    have := card_insert_le x (insert y (univ.image f))
    have := card_insert_le y (univ.image f)
    omega
  cases u <;> first | exact base _ _ _ | simp [choices]

theorem outgoing {u w : U} (h : Keep u w) : w ∈ choices u := by
  cases h <;> simp [choices]

theorem incoming {u w y : U} (q : Keep u w) (e : Keep y u) : y ∈ choices u := by
  cases e <;> cases q

theorem present {u w : U} (q : Lost u w ∨ Lost w u) :
    ∃ f : Fin d → U, Function.Injective f ∧ ∀ j, s(u,f j) ∈ H ∧ cost u (f j) = 1 := by
  have sv (i : I) : ∃ f : Fin d → U, Function.Injective f ∧
      ∀ j, s(v i,f j) ∈ H ∧ cost (v i) (f j) = 1 :=
    ⟨x i,fun _ _ h => by simpa using h,fun j => ⟨mem_undirected.mpr (.inr (.xv i j)),rfl⟩⟩
  rcases q with q|q <;> cases q
  · exact ⟨sl,fun _ _ h => by simpa using h,fun j => ⟨mem_undirected.mpr (.inr (.ls j)),rfl⟩⟩
  · exact sv _
  · exact sv _
  · exact sv _
  · exact sv _
  · exact ⟨tl,fun _ _ h => by simpa using h,fun j => ⟨mem_undirected.mpr (.inr (.lt j)),rfl⟩⟩

theorem missing {u w : U} (e : s(u,w) ∈ (G).E) (ne : s(u,w) ∉ H) :
    Lost u w ∨ Lost w u := by
  rcases mem_undirected.mp e with (h|h)|(h|h)
  · exact (ne (mem_undirected.mpr (.inl h))).elim
  · exact .inl h
  · exact (ne (mem_undirected.mpr (.inr h))).elim
  exact .inr h

theorem light : Light G H d := by
  refine ⟨subset,?_⟩
  intro u w e ne
  have miss := missing e ne
  obtain ⟨f,inj,sel⟩ := present miss
  have one : cost u w = 1 := by
    rcases miss with p|p
    · exact (absent p).2.2
    rw [sym]; exact (absent p).2.2
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact ⟨(sel j).1,((sel j).2.trans one.symm).le⟩

theorem legitimate (hd : m+3 ≤ d) : Initialized G H d := by
  apply initialized light
  intro u w h
  apply le_trans _ ((few u).trans hd)
  apply card_le_card
  intro y hy
  rcases mem_undirected.mp (mem_nbr.mp hy) with g|g
  · exact outgoing g
  exact incoming h g


end WA.NearExample
