import DynamicSpanners.Cluster

namespace DynamicSpanners
open Finset
variable {V I : Type*} [LinearOrder V] [Fintype V] [DecidableEq I]

/-- Disjoint right-hand groups with common left vertices. Each group consists
of all arcs sent from L into that group's right side. -/
def bipart (L : Finset V) (label : V → I) (i : I) :=
  L ×ˢ ((univ \ L).filter (fun v => label v = i))

theorem bipart_nbr {L : Finset V} {u : V} (a : u ∈ L) (label : V → I) (i : I) :
    nbr (bipart L label i) u = (univ \ L).filter (fun v => label v = i) := by
  ext v
  simp [nbr,bipart,a]

theorem bipart_degree {L : Finset V} {s : ℕ} {label : V → I} {i : I}
    (right : ((univ \ L).filter (fun v => label v = i)).card = s) :
    Degree (bipart L label i) s := by
  intro u
  apply le_trans _ right.le
  exact card_le_card fun v h => (mem_product.mp (mem_filter.mp h).2).2

/-- Even a deduplicated unoriented union must pay one spoke per left vertex
per group. H can store either or both arc orientations of any projected edge. -/
theorem forced_spokes (L : Finset V) (label : V → I) (groups : Finset I)
    (S : I → Finset V) (d s : ℕ) (small : d < s)
    (right : ∀ i ∈ groups, ((univ \ L).filter (fun v => label v = i)).card = s)
    (hit : ∀ i ∈ groups, Hits (bipart L label i) (S i) d)
    (H : Graph V) (sub : ∀ i ∈ groups, Sub (A5 (bipart L label i) (S i)) H) :
    L.card * groups.card ≤ H.card := by
  let key := fun e : V × V => if e.1 ∈ L then (e.1,label e.2) else (e.2,label e.1)
  have covered : L ×ˢ groups ⊆ H.image key := by
    rintro ⟨u,i⟩ a
    obtain ⟨l,r⟩ := mem_product.mp a
    let g := bipart L label i
    have big : d < (nbr g u).card := by
      unfold g
      rw [bipart_nbr l, right i r]
      exact small
    have ne : (centers g (S i) u).Nonempty := by
      rw [← card_pos, centers, first_size]
      exact lt_min (by decide) (card_pos.mpr (hit i r u big))
    obtain ⟨v,b⟩ := ne
    have adj : Adj (A5 g (S i)) u v := spoke b
    have f : v ∈ nbr g u := mem_nbr.mpr (center_spec b).1
    rw [show nbr g u = _ from bipart_nbr l label i] at f
    obtain ⟨off,eq⟩ := mem_filter.mp f
    have nl := (mem_sdiff.mp off).2
    rcases sub i r adj with e | e
    · exact mem_image.mpr ⟨(u,v),e,by simp [key,l,eq]⟩
    · exact mem_image.mpr ⟨(v,u),e,by simp [key,nl,eq]⟩
  rw [← card_product]
  exact (card_le_card covered).trans card_image_le


namespace Example

abbrev Vertex (N t s : ℕ) := Fin (N + t*s)
def left (N t s : ℕ) : Finset (Vertex N t s) := univ.filter fun v => v.val < N
def tag {N t s : ℕ} (v : Vertex N t s) : ℕ := (v.val-N)/s

theorem left_count (N t s : ℕ) : (left N t s).card = N := by
  let f : Fin N ↪ Vertex N t s :=
    ⟨fun v => ⟨v.val, by omega⟩, fun a b h => Fin.ext (congrArg (fun x : Vertex N t s => x.val) h)⟩
  have eq : left N t s = univ.map f := by
    ext v
    constructor
    · intro a
      exact mem_map.mpr ⟨⟨v.val,(mem_filter.mp a).2⟩,mem_univ _,rfl⟩
    · intro a
      obtain ⟨i,_,rfl⟩ := mem_map.mp a
      exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  rw [eq,card_map,card_univ,Fintype.card_fin]

theorem right_count (N t s : ℕ) (sp : 0 < s) (i : ℕ) (hi : i ∈ range t) :
    ((univ \ left N t s).filter (fun v => tag v = i)).card = s := by
  have im := Nat.mul_le_mul_right s (show i+1 ≤ t from mem_range.mp hi)
  rw [Nat.succ_mul] at im
  let f : Fin s ↪ Vertex N t s :=
    ⟨fun v => ⟨N + i*s + v.val, by omega⟩, by
      intro a b h
      have h' : N + i*s + a.val = N + i*s + b.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have eq : (univ \ left N t s).filter (fun v => tag v = i) = univ.map f := by
    ext v
    constructor
    · intro a
      obtain ⟨out,eq⟩ := Finset.mem_filter.mp a
      have vn : N ≤ v.val := le_of_not_gt fun e => (mem_sdiff.mp out).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
      change (v.val-N)/s = i at eq
      let r := (v.val-N)%s
      have div := Nat.mod_add_div (v.val-N) s
      rw [eq, Nat.mul_comm s i] at div
      refine mem_map.mpr ⟨⟨r,Nat.mod_lt _ sp⟩,mem_univ _,Fin.ext ?_⟩
      change N + i*s + ((v.val-N)%s) = v.val
      omega
    · intro a
      obtain ⟨j,_,rfl⟩ := mem_map.mp a
      refine Finset.mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
      · intro h
        have le : N+i*s+j.val < N := (mem_filter.mp h).2
        omega
      change (N+i*s+j.val-N)/s = i
      refine le_antisymm ?_ ((Nat.le_div_iff_mul_le sp).mpr (by omega))
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul sp,Nat.succ_mul]; omega
  rw [eq,card_map,card_univ,Fintype.card_fin]

theorem instance_bound (N t s d : ℕ) (ds : d < s)
    (S : ℕ → Finset (Vertex N t s)) (H : Graph (Vertex N t s))
    (hit : ∀ i ∈ range t, Hits (bipart (left N t s) tag i) (S i) d)
    (sub : ∀ i ∈ range t, Sub (A5 (bipart (left N t s) tag i) (S i)) H) :
    (∀ i ∈ range t, Degree (bipart (left N t s) tag i) s) ∧ N*t ≤ H.card := by
  have right := right_count N t s (by omega)
  have h := forced_spokes _ _ _ S d s ds right hit H sub
  rw [left_count,card_range] at h
  exact ⟨fun i e => bipart_degree (right i e),h⟩

end Example
end DynamicSpanners
