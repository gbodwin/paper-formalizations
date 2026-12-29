import VFTEmulators.ChronoMass
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter Live Length
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] {S : Graph V} {k : ℕ}
  (D : View B S k) (τ : ℕ) {j b d f : ℕ} {h g : List (Sym2 V)} {e : Sym2 B}

theorem two_form {uv : V × V} (he : e ∈ D.G) (m : uv ∈ psi D τ 1 e) :
    ∃ x y z, e = s(x,y) ∧ uv = (D.π x,D.π z) ∧ D.π z ∉ D.F e ∧
      s(y,z) ∈ D.G ∧ D.rank s(y,z) < D.rank e := by
  obtain ⟨_,p,hp⟩ := mem_filter.mp m
  rw [fresh,now D τ he] at hp
  obtain ⟨_,⟨⟨_,_,alt⟩,_,avoid⟩,⟨x,z,t,rfl⟩,top⟩ := mem_filter.mp hp
  obtain ⟨len,_,_,_,_⟩ := alternating_info alt
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by intro h;simp [h] at len)
  rw [List.length_cons,Nat.succ.injEq] at len
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp len
  have lt : D.rank c < D.rank a := by simpa [compares] using alternating_zig alt [] a c [] rfl
  have eq : e = a := by
    rcases List.mem_cons.mp top.1 with h|h
    · exact h
    rw [List.mem_singleton.mp h] at top
    exact (lt.not_ge (top.2 a (by simp))).elim
  subst a
  obtain ⟨y,eq,_,r⟩ := t.front
  obtain ⟨v,rfl,adj,u⟩ := r.front
  rw [u.empty] at adj lt avoid
  exact ⟨x,y,z,eq,rfl,disjoint_left.mp (avoid e (by simp))
    (mem_biUnion.mpr ⟨s(y,z),by simp,by rw [parents_pair];simp⟩),adj.2,lt⟩

theorem two_count (he : e ∈ D.G) (hb : 0 < b) (loc : Local D b g)
    (inc : ∀ a ∈ D.G, projectEdge D.π a ∈ g) : (psi D τ 1 e).card ≤ 2*b := by
  let key := fun q : Bool × Fin b =>
    let p := directed (projectEdge D.π e) q.1
    let a := ((incidentList g p.2)[bucket b g p.2 (projectEdge D.π e)*b+q.2.val]?).getD
      (projectEdge D.π e)
    (p.1,nextVertex p.2 a)
  have sub : psi D τ 1 e ⊆ univ.image key := by
    intro uv m
    obtain ⟨x,y,z,rfl,rfl,_,adj,_⟩ := two_form D τ he m
    have eq := loc _ he _ adj y (by simp) (by simp)
    obtain ⟨w,dir⟩ := dir_pair (D.π x) (D.π y)
    let l := incidentList g (D.π y)
    let a := projectEdge D.π s(y,z)
    let u := l.idxOf a
    let i : Fin b := ⟨u%b,Nat.mod_lt _ hb⟩
    have get : l[bucket b g (D.π y) (projectEdge D.π s(x,y))*b+i.val]? = some a := by
      rw [eq]
      change l[u/b*b+u%b]? = _
      rw [mul_comm,add_comm,Nat.mod_add_div]
      exact List.getElem?_idxOf (incident_mem (inc _ adj) (by unfold a;rw [proj_pair]; simp))
    refine mem_image.mpr ⟨(w,i),mem_univ _,?_⟩
    rw [← proj_pair D.π x y] at dir
    simp only [key,dir]
    unfold l a at get
    rw [get,Option.getD_some,proj_pair,next_pair]
  exact (card_le_card sub).trans (card_image_le.trans (by simp))
end
end VFTEmulators.Chrono
