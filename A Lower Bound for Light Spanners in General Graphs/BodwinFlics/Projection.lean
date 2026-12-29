import BodwinFlics.Embedding

/-! §2.3. Project a short walk between ports. Keep an exact ordered list
of its heavy edges, together with the cost of joining each consecutive
pair of incidences (including the two boundary incidences). -/
namespace BodwinFlics
open SimpleGraph LightSpanners
variable {V : Type*} {G : SimpleGraph V} {u v : V}

def joins {u v : V} (p : G.Walk u v) (a b : V) : List ((V × V) × (V × V)) :=
  match p with
  | @Walk.nil _ _ x => [((x,a),(x,b))]
  | @Walk.cons _ _ x y _ _ q => ((x,a),(x,y)) :: joins q x b

theorem joins_length (p : G.Walk u v) (a b : V) : (joins p a b).length = p.length+1 := by
  induction p generalizing a with
  | nil => simp [joins]
  | cons _ _ ih => simp [joins,ih]

def steps {B : ℕ} (ω : V × V → Fin B) (p : G.Walk u v) (a b : V) : ℕ :=
  ((joins p a b).map (fun t => gap (ω t.1,ω t.2))).sum

variable {n N B : ℕ} (h : 4*B*n ≤ N) (ω : Fin n × Fin n → Fin B)
  (F : SimpleGraph (Fin n)) {s : ℝ}

theorem port_short {u a v b : Fin n}
    (p : (cycleGraph N).Walk (port h ω u a) (port h ω v b))
    (hs : p.length ≤ 3*B) :
    u = v ∧ gap (ω (u,a),ω (v,b)) ≤ p.length := short_arc h p hs

set_option maxHeartbeats 650000 in
theorem project_walk (hs : 1 ≤ s) {x y : Fin N} {v b : Fin n}
    (p : (assembly (chordsOf h ω F)).Walk x y) (hy : y = port h ω v b)
    {u a : Fin n} (pre : (cycleGraph N).Walk (port h ω u a) x)
    (hl : (pre.length : ℝ) + walkWeight (weights (chordsOf h ω F) s) p ≤ 3*B) :
    ∃ q : F.Walk u v,
      q.edges.map (liftEdge h ω) = p.edges.filter (· ∈ chordsOf h ω F) ∧
      (steps ω q a b : ℝ) + q.length*s ≤ pre.length +
        walkWeight (weights (chordsOf h ω F) s) p := by
  induction p generalizing u a with
  | @nil x =>
    subst x
    simp only [walkWeight_nil, add_zero] at hl
    obtain ⟨rfl,hd⟩ := port_short h ω pre (by exact_mod_cast hl)
    refine ⟨.nil,by simp,?_⟩
    simpa [steps,joins] using (Nat.cast_le (α := ℝ) |>.mpr hd)
  | @cons x y z hx p ih =>
    rw [walkWeight_cons] at hl ⊢
    have hnon := walkWeight_nonneg (weights (chordsOf h ω F) s)
      (fun e => zero_le_one.trans (weights_ge hs e)) p
    rcases (expanded_adjacency h ω F).mp hx with hsc|⟨i,j,hij,hx',hy'⟩
    · have hn : s(x,y) ∉ chordsOf h ω F := fun he =>
        (valid_chords h ω F _ he).2 ((mem_edgeSet _).mpr hsc)
      have hw : weights (chordsOf h ω F) s s(x,y) = 1 := by simp [weights,hn]
      rw [hw] at hl ⊢
      obtain ⟨q,hq,hd⟩ := ih hy (pre.concat hsc) (by
        rw [Walk.length_concat, Nat.cast_add, Nat.cast_one]
        linarith)
      rw [Walk.length_concat,Nat.cast_add,Nat.cast_one] at hd
      refine ⟨q,by simp [hq,hn],by linarith⟩
    · have he : s(x,y) ∈ chordsOf h ω F := (chord_iff h ω F).mpr ⟨i,j,hij,hx',hy'⟩
      have hw : weights (chordsOf h ω F) s s(x,y) = s := by simp [weights,he]
      rw [hw] at hl ⊢
      have hpre : pre.length ≤ 3*B := by
        have : (pre.length:ℝ) ≤ 3*B := by linarith
        exact_mod_cast this
      obtain ⟨rfl,hgap⟩ := port_short h ω (pre.copy rfl hx') (by rw [Walk.length_copy]; exact hpre)
      simp only [Walk.length_copy] at hgap
      have hgap' := (Nat.cast_le (α := ℝ)).mpr hgap
      subst x y
      obtain ⟨q,hq,hd⟩ := ih hy (u := j) (a := u) .nil (by
        simp only [Walk.length_nil, Nat.cast_zero]
        linarith [Nat.cast_nonneg (α := ℝ) pre.length])
      refine ⟨.cons hij q,by simp [hq,he,liftEdge_pair],?_⟩
      simp only [steps,joins,List.map_cons,List.sum_cons,Walk.length_cons,Nat.cast_add,
        Nat.cast_one,Walk.length_nil,Nat.cast_zero] at hd ⊢
      linarith

end BodwinFlics
