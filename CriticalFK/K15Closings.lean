import CriticalFK.K13Plan
import CriticalFK.P1853Main
import CriticalFK.P1621Close
import CriticalFK.P1831Close
import CriticalFK.P1833Main
import CriticalFK.H22Plan
import CriticalFK.P1621Use

/-! K15: what becomes a projection or closed with the installed corrections: the clause of K13 on the exploration (reader H18), and the good charts of reader H22. -/
namespace CriticalFK

/-- **The clause of K13 for all surfaces of both kinds**: the last clause of the extraction. -/
theorem P1831.Installed_of : P1831.Installed := fun _ _ _ _ hx => P589.surface_explored hx

theorem P1832.Gap0_of : P1832.Gap0 := fun _ _ _ _ hx _ => P589.surface_explored hx

/-- **One conditional law of the tree given the marked sphere, for all surfaces** (the half of `P701.Gap2` which did not follow from `IsSurface` before). -/
theorem P1621.CommonTree_of (h1 : S02.CLE4SphereLaw) (h2 : S10.P6_1) (h3 : S44.R_jumpNodes) : P1621.CommonTree := by
  obtain ⟨q, hq, h⟩ := K13.commonTree_plan (P1853.Gap1_of h1 h2 h3)
  exact ⟨q, hq, fun κ Ω _ x hx => h κ Ω x hx (P589.surface_explored hx)⟩

/-- `P701.Gap2` (one system of readers for ALL surfaces) is now the statement on the readers alone. -/
theorem P701.Gap2_iff (h1 : S02.CLE4SphereLaw) (h2 : S10.P6_1) (h3 : S44.R_jumpNodes) : P701.Gap2 ↔ P1621.UniversalReaders :=
  P1621.universalView_iff.trans (and_iff_left (P1621.CommonTree_of h1 h2 h3))

open I01 in
/-- What the plan of P701 uses of `P701.Gap2`: for any two surfaces one system of Borel readers, whose law of the tree serves all surfaces. -/
theorem P701.PairViews_of (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (h6 : S10.P6_1) (h7 : S44.R_jumpNodes) :
    ∃ q : ProbabilityTheory.Kernel MarkedTarget S12.PrimaryInput, ProbabilityTheory.IsMarkovKernel q ∧
      (∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → P1621.HasTreeLaw q x) ∧ P1621.PairReaders := by
  obtain ⟨q, hq, h⟩ := P1621.CommonTree_of hC h6 h7
  exact ⟨q, hq, h, P1621.PairReaders_of h1 h3 hT hC h9⟩

/-! The texts of `K13Users.lean`, which have the clause as a hypothesis, are now the old texts word for word. -/

theorem P1586.InteriorContents_of (h : K13.InteriorContents) : P1586.InteriorContents := fun Ω _ x hx => h Ω x hx (P589.surface_explored hx)

theorem P1586.LocalTouch_of (h : K13.LocalTouch) : P1586.LocalTouch := fun Ω _ x hx => h Ω x hx (P589.surface_explored hx)

theorem P1621.PairWeyl_of (h : K13.PairWeyl) : P1621.PairWeyl := fun κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy =>
  h κ κ' Ω Ω' x y T T' F F' L N t hx hy (P589.surface_explored hx.1) (P589.surface_explored hy.1)

theorem P1621.PairBalls_of (h : K13.PairBalls) : P1621.PairBalls := fun Ω Ω' _ _ x y T T' F F' L N t hx hy =>
  h Ω Ω' x y T T' F F' L N t hx hy (P589.surface_explored hx.1) (P589.surface_explored hy.1)

namespace P1831

/-- **Unit 8.7 (c)**: `P1831.U8_7c_of` with both hypotheses put in. The marks of a surface of exact size are free by its last clause. -/
theorem U8_7c_closed (u : Uses) (hf : I01.FieldInputMeasurable) (hP : I01.P8_5_surface) (hL : S16.L8_6) (hE : S03.E3_1a) (hE' : S03.E3_1b)
    (hC : S09.P5_16) (hA : S09.P5_17) : I01.U8_7c_actual :=
  U8_7c_of u hf hP hL hE hE' hC hA (P1833.Gap8_of u.sphere u.whole) Installed_of

/-- **Unit 8.7 (e)**, in the same way. -/
theorem U8_7e_closed (u : Uses) (hf : I01.FieldInputMeasurable) (hP : I01.P8_5_surface) (hL : S16.L8_6) (hE : S03.E3_1a) (hE' : S03.E3_1b)
    (hC : S09.P5_16) (hA : S09.P5_17) : I01.U8_7e_actual :=
  U8_7e_of u hf hP hL hE hE' hC hA (P1833.Gap8_of u.sphere u.whole) Installed_of

end P1831

/-- **`P1300.Balanced` is the good event of reader H22.** -/
theorem H22.balanced_iff (c : I01.FiniteChartCode) (P : ℝ) (x : I01.PalmSample) (m : I01.MosaicMarks) : P1300.Balanced c P x m ↔ H22.Balanced c P x m :=
  ⟨fun h => ⟨h, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, fun h => h.1⟩

/-- `P1402.Gap1` is now exactly what the plan H22 proves. -/
theorem H22.Gap1_installed (h : H22.FixedMarks) : P1402.Gap1 := H22.Gap1_of_installed H22.balanced_iff h

end CriticalFK
#print axioms CriticalFK.P1831.Installed_of
#print axioms CriticalFK.P1832.Gap0_of
#print axioms CriticalFK.P701.Gap2_iff
#print axioms CriticalFK.P701.PairViews_of
#print axioms CriticalFK.P1831.U8_7c_closed
#print axioms CriticalFK.P1831.U8_7e_closed
#print axioms CriticalFK.H22.Gap1_installed
