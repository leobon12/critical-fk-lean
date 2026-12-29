import CriticalFK.P221RouteEscape
import CriticalFK.P220ShortestRoutes
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N14_1RecordLimit

/-! Reversal and finite connection of actual wall routes. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

def reversedArc (a : WallArc) : WallArc := ⟨a.vertex, a.arc.rev⟩
def reversedRoute (r : List WallArc) : List WallArc := (r.map reversedArc).reverse

theorem reversedChain {r : List WallArc} (h : ArcChain r) :
    ArcChain (reversedRoute r) := by
  induction r with
  | nil => trivial
  | cons a r ih =>
    cases r with
    | nil => trivial
    | cons b r =>
      rw [reversedRoute, List.map_cons, List.reverse_cons]
      apply P220.chain_append (ih h.2) (show ArcChain [reversedArc a] from trivial)
        (a := reversedArc b) (b := reversedArc a)
      · simp [reversedRoute]
      · rfl
      · simpa [reversedArc, Lib.N31_6.start_rev, Lib.N31_6.finish_rev] using h.1.symm

theorem reversed_route {S : S10.WallSystem} {U : Set Sph} {x y : WallPoint}
    {r : List WallArc} (hr : IsLocalRoute S U x y r) :
    IsLocalRoute S U y x (reversedRoute r) := by
  rcases hr with ⟨rfl, rfl, hx⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hc⟩
  · exact Or.inl ⟨rfl, rfl, hx⟩
  refine Or.inr ⟨reversedArc b, reversedArc a, ?_, ?_, hbv, hav, ?_, ?_, ?_,
    reversedChain hc⟩
  · simp [reversedRoute, hb]
  · simp [reversedRoute, ha]
  · exact (Lib.N31_6.start_rev _).trans hbf
  · exact (Lib.N31_6.finish_rev _).trans has
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    simpa [reversedArc, WallArc.In, Lib.N14_1.trace_rev_eq] using hi e he

theorem finite_distance_reverse {S : S10.WallSystem} {U : Set Sph} {x y : WallPoint}
    (h : localWallDistance S U x y < ⊤) : localWallDistance S U y x < ⊤ := by
  obtain ⟨r, hr⟩ := (P220.localWallDistance_lt_top_iff _ _ _ _).mp h
  exact (P220.localWallDistance_lt_top_iff _ _ _ _).mpr ⟨_, reversed_route hr⟩

theorem finite_distance_trans {S : S10.WallSystem} {U : Set Sph} {x y z : WallPoint}
    (h : localWallDistance S U x y < ⊤) (h' : localWallDistance S U y z < ⊤) :
    localWallDistance S U x z < ⊤ :=
  (P220.localWallDistance_triangle _ _ _ _ _).trans_lt (by simpa using And.intro h h')

theorem finite_full_distance_of_depth {d : DepthReader} (hd : IsGraphDepth d)
    {S : S10.WallSystem} {root : ℕ} {x y : WallPoint}
    (hx : x.2 ∈ wallTrace S x.1) (hy : y.2 ∈ wallTrace S y.1)
    (hxd : d S root x.1 < ⊤) (hyd : d S root y.1 < ⊤) :
    localWallDistance S univ x y < ⊤ := by
  obtain ⟨p, q, r, hr⟩ := (P220.graphDepth_lt_top_iff hd S root x.1).mp hxd
  obtain ⟨p', q', t, ht⟩ := (P220.graphDepth_lt_top_iff hd S root y.1).mp hyd
  have hr' := (P220.localWallDistance_lt_top_iff _ _ _ _).mpr ⟨_, reversed_route hr⟩
  have ht' := (P220.localWallDistance_lt_top_iff _ _ _ _).mpr ⟨_, ht⟩
  have hzero (j : ℕ) (a b : Sph) (ha : a ∈ wallTrace S j) (hb : b ∈ wallTrace S j) :
      localWallDistance S univ (j, a) (j, b) < ⊤ := by
    rw [P220.fullWallDistance_zero S j a b ha hb]
    exact ENat.natCast_lt_top 0
  exact finite_distance_trans (hzero _ _ _ hx (P220.route_endpoints hr).2.2)
    (finite_distance_trans hr' (finite_distance_trans
      (hzero _ _ _ (P220.route_endpoints hr).1.2 (P220.route_endpoints ht).1.2)
      (finite_distance_trans ht' (hzero _ _ _ (P220.route_endpoints ht).2.2 hy))))

theorem local_contact_finite (S : S10.WallSystem) (U : Set Sph) (i j : ℕ) (z : Sph)
    (hz : z ∈ U) (hi : z ∈ wallTrace S i) (hj : z ∈ wallTrace S j) :
    localWallDistance S U (i, z) (j, z) < ⊤ := by
  let c := Curve.ofRaw (ContinuousMap.const _ z)
  have hc : c.trace = {z} := by simp [c, Lib.N4_7Dim.trace_ofRaw]
  have hs : c.start = z := Lib.N4_3Rep.start_ofRaw _
  have hf : c.finish = z := Lib.N4_3Rep.finish_ofRaw _
  let a : WallArc := ⟨i, c⟩
  let b : WallArc := ⟨j, c⟩
  have ha : a.In S U := ⟨by simpa [a, hc] using hi, by simpa [a, hc] using hz⟩
  have hb : b.In S U := ⟨by simpa [b, hc] using hj, by simpa [b, hc] using hz⟩
  apply (P220.localWallDistance_lt_top_iff _ _ _ _).mpr
  refine ⟨[a, b], Or.inr ⟨a, b, rfl, rfl, rfl, rfl, hs, hf, ?_,
    ⟨hf.trans hs.symm, trivial⟩⟩⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> assumption

end CriticalFK.P221
