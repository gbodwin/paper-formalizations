import LinkGraph
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}
variable {N : Naming vs}

theorem transfer (u : DenseScale s) (dp : DP s (attained s) vs.length p k)
    (fit : p≤vs.length*vs.length) (hn : 0<vs.length) (nd : vs.Nodup)
    (a : Valid G vs) (g : U.Nodup) (q : Within U vs) (le : U.length≤p) :
    ∃ S : List (V × V), S.length≤k ∧
    ∀ x y, (x,y)∈U → ∀ c m, Trip G x y c m →
      ∃ j l, j≤c ∧ Trip (fun x y r => G x y r ∧ (x,y)∈S) x y j l := by
  obtain ⟨N⟩ := naming hn
  obtain ⟨b,i⟩ := u.unit
  obtain ⟨v,w⟩ := N.data q g
  have t : Within (pool vs G) vs := fun _ z => squareMem.mp (sel.mp z).1
  obtain ⟨v',w'⟩ := N.data t (sub.nodup (gridND nd nd))
  obtain ⟨H,r,y,h⟩ := atMost dp fit v' v w' w (by simpa using le)
    (priced N a u i)
  refine ⟨H.map (pair N.read),by simpa using h,?_⟩
  intro x z m c l tr
  obtain ⟨L,p,e⟩ := send N a s b tr
  obtain ⟨M,j,o⟩ := y (pair N.name (x,z)) (List.mem_map.mpr ⟨_,m,rfl⟩) L p
  obtain ⟨t,k,g',e'⟩ := readBack a s b r j
  change Trip _ (N.read (N.name x)) (N.read (N.name z)) _ _ at g'
  rw [N.undo x (q _ m).1,N.undo z (q _ m).2] at g'
  exact ⟨_,_,reflect u i (by rw [← e',← e];exact o),g'⟩

end Bridge.Clean.Distance.Link
