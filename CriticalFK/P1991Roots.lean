import CriticalFK.P1991Defs
import CriticalFK.P1992
import CriticalFK.P1992Start

/-! P1991: **the two sides of the central loop** (`roots_of : ForTwo TwinRoots`), from the matching of walls and roots of P1992 (`Matched`, `root_match`, `root_full`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Input IsExploration caller rootCaller IsRoot)
open P1552 (Full Visits Tour)
open P1864 (signs)
open P1992 (Sound Matched)

variable {r r' : P1832.Tour}

/-- The coin of a root. -/
theorem coin_match {f : Sph ≃ₜ Sph} (h : Sound r) (h' : Sound r') (hM : Matched f r r') {n n' : ℕ} {b : Bool} (hn : IsRoot r.2.1 b n) (hn' : IsRoot r'.2.1 b n') :
    (caller r'.2.1 n').interiorSide = (caller r.2.1 n).interiorSide := by
  obtain ⟨W, t, x1, x2, x3, x4, x5, x6⟩ := P1992.root_full h.fine.seen hn (P1551.centred h.fine.shown)
  obtain ⟨W', t', y1, y2, y3, y4, y5, y6⟩ := P1992.root_full h'.fine.seen hn' (P1551.centred h'.fine.shown)
  obtain ⟨X, z1, z2, z3⟩ := hM.carry h.fine.seen x1
  obtain rfl := P1992.wall_one h'.fine.seen z1 y1 (by rw [z2, x4, y4, hM.centre])
  have ht : t' = t := by
    refine ((P209.side_cases t t').resolve_right fun k => ?_)
    have q1 := P1827.zero4_opp y2 t
    rw [← k, y5, (z3 t).2, x5] at q1
    exact iff_not_self q1
  subst ht
  exact y6.trans x6.symm

/-- A root has the least number of its region. -/
theorem root_names (h : Sound r) {n : ℕ} {b : Bool} (hn : IsRoot r.2.1 b n) : K13.Names r.2.1 (S11.callerRegion (K13.alone r.2.1) 0 n) true n := by
  have := P1855.lead_zero h.fine.seen hn.1 hn.2.1
  unfold P1855.Lead at this
  rw [decide_eq_true hn.2.1] at this
  exact this

/-- The central walls correspond, from the clause of `MovedBase`. -/
theorem matched_base {z a : ℂ} (ha : a ≠ 0) (E : MovedBase z a r.2 r'.2)
    (hw : S10.SameSystem (P1018.mapSystem (move z a ha).symm (S10.walls false (signs r))) (S10.walls false (P1915.pull z a (signs r)))) : Matched (move z a ha).symm r r' := by
  have e : signs r' = P1915.pull z a (signs r) := E.field
  refine ⟨by rw [e]; exact hw, ?_⟩
  rw [Homeomorph.image_symm, move_coe]
  exact E.root

theorem twin_roots {z a : ℂ} (ha : a ≠ 0) {w w' : Full} {V V' : Visits} (h : Sound (w.1.1,w.2)) (h' : Sound (w'.1.1,w'.2))
    (hM : Matched (move z a ha).symm (w.1.1,w.2) (w'.1.1,w'.2)) (T : Tour w V) (T' : Tour w' V') : TwinRoots z a w V w' V' := by
  refine ⟨coin_match h h' hM (T.1.roots true) (T'.1.roots true),fun b => ⟨?_,root_names h (T.1.roots b),root_names h' (T'.1.roots b)⟩⟩
  have := P1992.root_match h h' hM (T.1.roots b) (T'.1.roots b)
  rw [Homeomorph.image_symm, move_coe] at this
  exact this

/-- **`ForTwo TwinRoots`**, from named steps only. -/
theorem roots_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) : ForTwo TwinRoots := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N hx hy q q' hq hq' z a ha
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := K13.surface_finite hx.1
  have hw := P1853.field_ae hC h6 (P1915.pull_walls H ⟨m1, m2, m3, m4, m5, hl, hd⟩ z ha) (K13.surface_onSphere hx.1) hq
  have hX := P1992.lower hF hx.1 hq ((P1992.sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hx.1 hq).and hw)
  have hY := P1992.lower hF hy.1 hq' (P1992.sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hy.1 hq')
  refine ⟨_,_,hX,hY,fun w k w' k' E V V' hV hV' => ?_⟩
  exact twin_roots ha k.1.1.sound k'.1.sound (matched_base ha (r := (w.1.1,w.2)) (r' := (w'.1.1,w'.2)) E k.2) hV hV'

end CriticalFK.P1991
#print axioms CriticalFK.P1991.roots_of
