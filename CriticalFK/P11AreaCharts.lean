import CriticalFK.P11LocalRemoval
import CriticalFK.P11SphereInversion
import MoT.S03A4
import MoT.S15O3D

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open ST2 MoT MoT.Anc

def inversePoleWindow (t : PoleParameters) : Window :=
  P10.mobiusWindow t.1.1 (t.1.2.1 - t.1.1 * t.1.2.2)

def inversePoleLocal (t : PoleParameters) : ℂ → ℂ :=
  P10.mobiusLocal 1 (-t.1.2.2) t.1.1 (t.1.2.1 - t.1.1 * t.1.2.2)

theorem inversePole_conf (t : PoleParameters) : Conf (inversePoleLocal t) (inversePoleWindow t) ⊤ := by
  apply P10.mobiusLocal_conf
  convert t.2 using 1
  ring

theorem pole_cover (t : PoleParameters) :
    points (puncture t.1.2.2) ∪ points (inversePoleWindow t) = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases hz : z = t.1.2.2
  · right
    change t.1.1 * z + (t.1.2.1 - t.1.1 * t.1.2.2) ≠ 0
    rw [hz]
    convert t.2 using 1
    ring
  · exact Or.inl hz

theorem inversePole_nonzero (t : PoleParameters) {z : ℂ}
    (hz : z ∈ points (inversePoleWindow t ⊓ puncture t.1.2.2)) : inversePoleLocal t z ≠ 0 := by
  apply div_ne_zero
  · simpa only [one_mul, ← sub_eq_add_neg, sub_ne_zero] using
      (show z ≠ t.1.2.2 from hz.2)
  · exact hz.1

theorem inversePole_reciprocal (t : PoleParameters) {z : ℂ}
    (hz : z ∈ points (inversePoleWindow t ⊓ puncture t.1.2.2)) :
    1 / inversePoleLocal t z = poleLocal t z := by
  unfold inversePoleLocal poleLocal P10.mobiusLocal
  rw [one_div_div]

theorem pole_transform {γ : ℝ} {h : PlaneField} {H : HMinusOne} {t : PoleParameters}
    (hT : FieldTransform (Q γ) (poleHomeomorph t) (localField (Q γ) H) h) :
    restrictField (puncture t.1.2.2) (localField (Q γ) H) =
      chg γ (puncture t.1.2.2) (poleLocal t) h := by
  have hp := hT ⊤ _ _ (poleLocal_conf t) (fun z hz => poleHomeomorph_pt t hz)
  rw [restrict_top] at hp
  exact pullAdd_of_relation (poleLocal_conf t) ((poleLocal_conf t).corr_cont γ) hp

theorem inversePole_transform {γ : ℝ} {h k : PlaneField} {H : HMinusOne} {t : PoleParameters}
    (hT : FieldTransform (Q γ) (poleHomeomorph t) (localField (Q γ) H) h)
    (hk : NegSobolev (1 / 8) k)
    (hI : chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
      restrictField deletedPlane k) :
    restrictField (inversePoleWindow t) (localField (Q γ) H) =
      chg γ (inversePoleWindow t) (inversePoleLocal t) k := by
  let V := inversePoleWindow t
  let R := V ⊓ puncture t.1.2.2
  have hgc := inversePole_conf t
  have hgr : Conf (inversePoleLocal t) R deletedPlane :=
    ⟨hgc.diff.mono inf_le_left, hgc.inj.mono inf_le_left,
      fun z hz => (S03F3.mem_deleted _).2 (inversePole_nonzero t hz)⟩
  have he : restrictField R (localField (Q γ) H) =
      restrictField R (chg γ V (inversePoleLocal t) k) := by
    rw [S03S2.rest_chg γ hgc inf_le_left, ← S03S2.chg_rest γ hgr le_top k, ← hI,
      chg_comp γ S04C1.conf_inv_plane hgr,
      S03S2.chg_rest γ (S04C1.conf_inv_plane.comp hgr) le_top h]
    change restrictField R (localField (Q γ) H) = chg γ R (fun z => 1 / inversePoleLocal t z) h
    rw [S03S2.chg_congr' γ (fun z hz => inversePole_reciprocal t hz) h]
    have hp := congrArg (restrictField R) (pole_transform hT)
    rw [S03S2.rest_rest inf_le_right le_top,
      S03S2.rest_chg γ (poleLocal_conf t) inf_le_right] at hp
    exact hp
  apply localField_remove_point (S15O3.chg_neg γ hgc (by norm_num) (by norm_num) hk) t.1.2.2
  intro φ hφ
  let ψ : Test R := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz =>
    ⟨φ.tsupport_subset hz, fun hzp => hφ (hzp ▸ hz)⟩⟩
  have hh := congrArg (fun f : Fld R => f ψ) he
  rw [Lib.N21_2Fin.restrict_eval (show R ≤ ⊤ from le_top) _ ψ (planeTest φ) rfl,
    Lib.N21_2Fin.restrict_eval (show R ≤ V from inf_le_left) _ ψ φ rfl] at hh
  rw [Lib.N21_2Fin.restrict_eval (show V ≤ ⊤ from le_top) _ φ (planeTest φ) rfl]
  exact hh

theorem areaRule_chart_limit {γ : ℝ} {U V : Window} {h : Fld U}
    (hh : AreaRule γ U h) {f : ℂ → ℂ} (hf : Conf f V U) :
    QuantumZipper.IsVagueLimitOn (points V) (areaSeq γ (chg γ V f h))
      (qArea γ (chg γ V f h)) ∧ diffuseSupport (points V) (qArea γ (chg γ V f h)) := by
  have h := hh (fun _ => 0) continuousOn_const V f hf
  rw [regular_zero, add_zero] at h
  exact ⟨h.1, h.2.1⟩

theorem area_limit_cover {γ : ℝ} {U : Window} {h : Fld U} {W : ℕ → Window}
    (hW : ∀ i, W i ≤ U) (hc : points U ⊆ ⋃ i, points (W i))
    (hl : ∀ i, QuantumZipper.IsVagueLimitOn (points (W i))
      (areaSeq γ (restrictField (W i) h)) (qArea γ (restrictField (W i) h))) :
    QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h) := by
  obtain ⟨μ, hμ⟩ := S03A2.Rep.glue (S03A2.areaS_fits γ U) (S03A2.area_rep γ h)
    hW (fun i => S03A2.areaS_fits γ (W i)) hc (fun i => S03A2.area_rep γ _) hl
  exact qArea_eq hμ

theorem pole_area_limit {γ : ℝ} {h k : PlaneField} {H : HMinusOne} {t : PoleParameters}
    (hT : FieldTransform (Q γ) (poleHomeomorph t) (localField (Q γ) H) h)
    (hh : AreaRule γ ⊤ h) (hk : AreaRule γ ⊤ k) (hn : NegSobolev (1 / 8) k)
    (hI : chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
      restrictField deletedPlane k) :
    QuantumZipper.IsVagueLimitOn univ (areaSeq γ (localField (Q γ) H))
      (qArea γ (localField (Q γ) H)) ∧ ∀ z, qArea γ (localField (Q γ) H) {z} = 0 := by
  let W : ℕ → Window := fun i => if i = 0 then puncture t.1.2.2 else inversePoleWindow t
  have ha := areaRule_chart_limit hh (poleLocal_conf t)
  have hb := areaRule_chart_limit hk (inversePole_conf t)
  rw [← pole_transform hT] at ha
  rw [← inversePole_transform hT hn hI] at hb
  have hcov : (univ : Set ℂ) ⊆ ⋃ i, points (W i) := by
    intro z _
    have hz : z ∈ points (puncture t.1.2.2) ∪ points (inversePoleWindow t) := by rw [pole_cover]; trivial
    rcases hz with hz | hz
    · exact mem_iUnion.2 ⟨0, by simpa [W] using hz⟩
    · exact mem_iUnion.2 ⟨1, by simpa [W] using hz⟩
  have hl := area_limit_cover (γ := γ) (U := ⊤) (h := localField (Q γ) H) (W := W)
    (fun _ => le_top) hcov (fun i => by
      by_cases hi : i = 0
      · have hw : W i = puncture t.1.2.2 := by simp [W, hi]
        rw [hw]
        exact ha.1
      · have hw : W i = inversePoleWindow t := by simp [W, hi]
        rw [hw]
        exact hb.1)
  refine ⟨hl, fun z => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ z))
  have hloc : qArea γ (restrictField (W i) (localField (Q γ) H)) {z} = 0 := by
    by_cases hi : i = 0
    · have hw : W i = puncture t.1.2.2 := by simp [W, hi]
      rw [hw]
      exact ha.2.1 z
    · have hw : W i = inversePoleWindow t := by simp [W, hi]
      rw [hw]
      exact hb.2.1 z
  rw [(S03A4.area_restrict (show W i ≤ ⊤ from le_top) hl).2,
    Measure.restrict_apply (measurableSet_singleton z),
    inter_eq_left.2 (singleton_subset_iff.2 hi)] at hloc
  exact hloc

end CriticalFK.P11
