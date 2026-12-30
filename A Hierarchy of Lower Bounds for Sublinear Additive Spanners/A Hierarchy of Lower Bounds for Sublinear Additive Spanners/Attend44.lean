import Visit44
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

def Attested := ∀ q d a, d<K → R.table.hit q d a → touches R q d a

theorem bottomHit : Attested (firstData F hl) := by
  intro q d a h m
  obtain rfl : d=0 := by omega
  change (if (0:ℕ)=0 then ∃ i≤l, a=num (path F q i) else a=0) at m
  rw [ite_eq_left rfl] at m
  obtain ⟨i,g,rfl⟩ := m
  exact ⟨path F q i,⟨(leaf F hl q).before g,(leaf F hl q).after g⟩,rfl⟩

theorem liftPass (q : Next F Q) {i : ℕ} (u : 0 < i) (v : i<2*l) {z : W}
    (p : Pass B.graph (B.port false (R.ask q.2 false)) (B.port true (R.ask q.2 true)) z) :
    Pass (nextBox F π B hl).graph (arrive B F π R.toRoutes q i)
      (depart B F π R.toRoutes q i) ((layout F π).put (walk F π R.ask q i) z) := by
  have a := (copy R F hl π q u v).orient p.1
  have b := (copy R F hl π q u v).orient p.2
  change (nextBox F π B hl).graph.Path ((layout F π).put _ (turn (side i) _ _)) ((layout F π).put _ (turn (side i) _ _)) 0 at a b
  unfold arrive depart enter Layout.exit
  rw [walkRow F π R.ask q v.le]
  cases s : side i <;> rw [s] at a b
  · exact ⟨b,a⟩
  exact ⟨a,b⟩

theorem nextHit (g : Attested R) : Attested (nextData R F hl π) := by
  intro q d a h m
  change hits R F π q d a at m
  let L := rail R F hl π q
  by_cases j : d<K
  · rw [hits,ite_eq_left j] at m
    obtain ⟨i,u,v,b,f,rfl⟩ := m
    obtain ⟨z,e,rfl⟩ := g q.2 d b j f
    obtain ⟨s,t⟩ := liftPass R F hl π q u v e
    exact ⟨_,⟨.join (L.before v.le) s,.join t (L.after v.le)⟩,(copy R F hl π q u v).tag d j.le z⟩
  obtain rfl : d=K := by omega
  simp only [hits,lt_self_iff_false,ite_false,ite_true] at m
  obtain ⟨i,e,rfl⟩ := m
  refine ⟨L.entry i,⟨L.before e,.join (L.localPath _ e) (L.after e)⟩,?_⟩
  exact tagK R F hl π (L.entry i)

end Ports
end
