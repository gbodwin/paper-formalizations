import DynamicSpanners.Edits.Moving

namespace DynamicSpanners
open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem export_mem {G : Graph V} {S : Finset V} {K : Graph V} {key : V × V}
    {r : (V × V) × V} :
    (key,r) ∈ exportTable G S K ↔ key ∈ K ∧ r ∈ exportKey G S key := by
  simp [exportTable]

def labels (G : Graph V) (S : Finset V) (K : Graph V) : Graph V :=
  (exportTable G S K).image fun a => (a.1.1,a.2.2)

theorem labels_size (G : Graph V) (S : Finset V) (K : Graph V) :
    (labels G S K).card ≤ K.card := card_image_le.trans (export_cost ..)

theorem candidate_stable {G : Graph V} {S : Finset V} {u v : V} {p : V × V}
    (off : p ∉ labels G S (dirty G S u v) ∪ labels (insert (u,v) G) S (dirty G S u v)) :
    candidates G S p = candidates (insert (u,v) G) S p := by
  let H := insert (u,v) G
  unfold candidates
  apply congrArg (fun x => Finset.image (fun a : (V × V) × (V × V) × V => a.2.1) x)
  ext ⟨k,r⟩
  simp only [mem_filter, export_mem, mem_product]
  by_cases has : k.1 ∈ S
  · by_cases d : k ∈ dirty G S u v
    · have elim (g : Graph V) (no : p ∉ labels g S (dirty G S u v))
          (a : r ∈ exportKey g S k) (b : k.1 = p.1) (c : r.2 = p.2) : False :=
        no (mem_image.mpr ⟨(k,r),export_mem.mpr ⟨d,a⟩,Prod.ext b c⟩)
      have x := elim G (fun e => off (mem_union.mpr (.inl e)))
      have y := elim H (fun e => off (mem_union.mpr (.inr e)))
      unfold H at y
      constructor
      · exact fun h => False.elim (x h.1.2 h.2.1 h.2.2.1)
      · exact fun h => False.elim (y h.1.2 h.2.1 h.2.2.1)
    · rw [export_stable has d]
  · simp [has]

theorem five_delta (G : Graph V) (S : Finset V) {u v : V} {W : ℕ}
    (deg : Degree (insert (u,v) G) W) :
    edits (A5 G S) (A5 (insert (u,v) G) S) ≤ 4 + 16*W + 8*S.card := by
  let H := insert (u,v) G
  let d := dirty G S u v
  let K := labels G S d ∪ labels H S d
  have a := changed (S ×ˢ S) K (fun p => pick (between G S p))
      (fun p => pick (between H S p)) (fun _ => pick_one _) (fun _ => pick_one _) (by
        intro p _ no
        rw [← exact_pair,← exact_pair,candidate_stable no])
  have b : K.card ≤ d.card + d.card :=
    (card_union_le ..).trans (Nat.add_le_add (labels_size ..) (labels_size ..))
  have c : d.card ≤ 4*W + 2*S.card := dirty_size S deg
  rw [Nat.add_assoc 4]
  exact (union_delta (stars G S) _ (stars H S) _).trans
    (Nat.add_le_add (star_delta G S u v) (a.trans (by omega)))

def cost (m : Mode) (W z : ℕ) := match m with
  | .three => 8+8*W
  | .five => 8+16*W+8*z

theorem emit_delta (G : Graph V) (S : Finset V) {u v : V} {W z : ℕ}
    (deg : Degree (insert (u,v) G) W) (m : Mode) (bound : m = .three ∨ S.card ≤ z) :
    edits (m.emit G S) (m.emit (insert (u,v) G) S) + 4 ≤ cost m W z := by
  cases m with
  | three =>
    rw [Mode.emit,Mode.emit,cost]
    have h := three_delta G S deg
    omega
  | five =>
    have size := bound.resolve_left (by intro a; cases a)
    rw [Mode.emit,Mode.emit,cost]
    have h := five_delta G S deg
    omega

end DynamicSpanners
