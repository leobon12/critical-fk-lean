import CriticalFK.P11SphereCircle
import CriticalFK.P11AreaTransport

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P11
open ST2

theorem circleRule_chart {γ : ℝ} {U V : Window} {h : Fld U}
    (hh : CircleRule γ U h) {F : ℂ → ℂ} (hF : Conf F V U) {g : PlaneField}
    (hg : restrictField V g = chg γ V F h) : CircleWindow γ V g := by
  apply hh (fun _ => 0) continuousOn_const V F hF g
  rwa [regular_zero, add_zero]

/-- Two ordinary sphere charts cover even the pole of the sampled Mobius
coordinate; the circle-area convergence is therefore global. -/
theorem pole_circle_area {γ : ℝ} {h k : PlaneField} {H : HMinusOne} {t : PoleParameters}
    (hT : FieldTransform (Q γ) (poleHomeomorph t) (localField (Q γ) H) h)
    (hhc : CircleRule γ ⊤ h) (hha : AreaRule γ ⊤ h)
    (hkc : CircleRule γ ⊤ k) (hka : AreaRule γ ⊤ k) (hn : NegSobolev (1 / 8) k)
    (hI : chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
      restrictField deletedPlane k) :
    vagueLocal univ (circleMeasure γ (localField (Q γ) H))
      (planeArea γ (localField (Q γ) H)) := by
  have ha := circleRule_chart hhc (poleLocal_conf t) (pole_transform hT)
  have hb := circleRule_chart hkc (inversePole_conf t) (inversePole_transform hT hn hI)
  have hl := pole_area_limit hT hha hka hn hI
  let W : ℕ → Window := fun i => if i = 0 then puncture t.1.2.2 else inversePoleWindow t
  have hcov : (univ : Set ℂ) ⊆ ⋃ i, points (W i) := by
    intro z _
    have hz : z ∈ points (puncture t.1.2.2) ∪ points (inversePoleWindow t) := by rw [pole_cover]; trivial
    rcases hz with hz | hz
    · exact mem_iUnion.2 ⟨0, by simpa [W] using hz⟩
    · exact mem_iUnion.2 ⟨1, by simpa [W] using hz⟩
  have hglobal := circleWindow_cover (U := ⊤) (W := W) (g := localField (Q γ) H)
    (fun _ => le_top) hcov (by rw [restrict_top]; exact hl.1)
    (fun i => by
      by_cases hi : i = 0
      · have hw : W i = puncture t.1.2.2 := by simp [W, hi]
        rw [hw]
        exact ha
      · have hw : W i = inversePoleWindow t := by simp [W, hi]
        rw [hw]
        exact hb)
  have hfinal := hglobal.2
  rw [restrict_top, ← planeArea_eq_of_limit hl.1 (hl.2 0)] at hfinal
  exact hfinal

end CriticalFK.P11
