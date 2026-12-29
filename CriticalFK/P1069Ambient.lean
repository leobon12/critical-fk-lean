import CriticalFK.P1069Slits
import CriticalFK.P1112SideLaw
import CriticalFK.P207AmbientRegularity
import CriticalFK.P204LocalLaw
import CriticalFK.P203PeriodLimit
import IGBlueprint.Lib.N79_1PosFrmPair
import IGBlueprint.Lib.N22_1PlaneAmbientLaw

/-! P1069: a regular plane field with independent Gaussian sides is the zero field of the complement of the loop,
moved by its two boundary values. Tests which cross the loop are included. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl restrictDist restrictDist_apply IsZBGFFExtOn measurable_restrictDist)
namespace CriticalFK.P1069
open S10

/-- The two boundary values. -/
def wallMean (W : Wall) (a b : ℝ) : ℂ → ℝ :=
  open scoped Classical in fun z => if z ∈ points (sideWindow W .left) then a else b

def wallShift (W : Wall) (a b : ℝ) : PlaneField := regular ⊤ (wallMean W a b)

theorem abs_wallMean (W : Wall) (a b : ℝ) (z : ℂ) : |wallMean W a b z| ≤ |a| + |b| := by
  unfold wallMean
  split_ifs
  · linarith [abs_nonneg b]
  · linarith [abs_nonneg a]

theorem measurable_wallMean (W : Wall) (a b : ℝ) : Measurable (wallMean W a b) := by
  classical
  exact Measurable.ite (sideWindow W .left).isOpen.measurableSet measurable_const measurable_const

theorem locInt_wallMean (W : Wall) (a b : ℝ) (S : Set ℂ) : LocallyIntegrableOn (wallMean W a b) S := by
  refine LocallyIntegrable.locallyIntegrableOn ?_ S
  exact (locallyIntegrable_const (|a| + |b|)).mono (measurable_wallMean W a b).aestronglyMeasurable
    (ae_of_all _ fun z => (abs_wallMean W a b z).trans (le_abs_self _))

theorem wallShift_apply (W : Wall) (a b : ℝ) (φ : PlaneTest) : wallShift W a b φ = ∫ z, wallMean W a b z * φ z :=
  Lib.N25_2.regular_apply (locInt_wallMean W a b _) φ

/-- The value on a side. -/
def sideVal (a b : ℝ) : Side → ℝ
  | .left => a
  | .right => b

theorem side_union {W : Wall} (hW : W.Valid) :
    (offWall W : Set ℂ) = points (sideWindow W .left) ∪ points (sideWindow W .right) := by
  rw [P209.points_sideWindow hW, P209.points_sideWindow hW, ← preimage_union]
  show (pt ⁻¹' W.loop.trace)ᶜ = _
  rw [← preimage_compl]
  exact congrArg _ (P209.wall_sides hW).union.symm

theorem side_disjoint {W : Wall} (hW : W.Valid) :
    Disjoint (points (sideWindow W .left)) (points (sideWindow W .right)) := by
  rw [P209.points_sideWindow hW, P209.points_sideWindow hW]
  exact (P209.wall_sides hW).disj.preimage pt

theorem wallMean_side {W : Wall} (hW : W.Valid) (a b : ℝ) (s : Side) {z : ℂ} (hz : z ∈ points (sideWindow W s)) :
    wallMean W a b z = sideVal a b s := by
  classical
  unfold wallMean
  cases s
  · exact ite_eq_left hz
  · exact ite_eq_right fun h => disjoint_left.1 (side_disjoint hW) h hz

theorem restrict_shift_side {W : Wall} (hW : W.Valid) (a b : ℝ) (s : Side) (T : PlaneField) :
    restrictField (sideWindow W s) (T + wallShift W a b) =
      restrictField (sideWindow W s) T + regular (sideWindow W s) fun _ => sideVal a b s := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  show _ = restrictField (sideWindow W s) T φ + regular (sideWindow W s) _ φ
  rw [Lib.N25_2.restrictField_eq le_top, Lib.N25_2.restrictField_eq le_top, restrictDist_apply, restrictDist_apply,
    Lib.N25_2.regular_apply (P202.locInt_const _ _)]
  show T _ + wallShift W a b _ = _
  rw [wallShift_apply, coe_testIncl le_top]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ points (sideWindow W s)
  · show _ * _ = _ * _
    rw [wallMean_side hW a b s hz]
  · show _ * φ z = _ * φ z
    rw [φ.zero_on_compl hz]
    show _ * (0 : ℝ) = _ * (0 : ℝ)
    rw [mul_zero, mul_zero]

theorem offWall_adm {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) : ZBAdmissible (offWall W) := by
  obtain ⟨U₁, -, a1, -, h1, -⟩ := exists_two_slits hW.1 hp
  exact InteractingSLE.GFF.zbAdmissible_mono h1 a1

theorem ext_restrict {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D U : Window} {X : Ω → PlaneField}
    (hX : IsZBGFFExtOn D ⊤ X P) : IsZBGFFExtOn D U (fun ω => restrictDist U (X ω)) P := by
  refine ⟨(measurable_restrictDist U).comp hX.measurable, hX.gaussian.comp_right (testIncl U ⊤),
    fun φ => hX.centered _, fun φ ψ => ?_⟩
  have h := hX.covariance_eq (testIncl U ⊤ φ) (testIncl U ⊤ ψ)
  rw [coe_testIncl le_top, coe_testIncl le_top] at h
  exact h

/-- **The ambient law.** -/
theorem wall_ambient {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace)
    (hthin : SmallCarpet ⊤ (pt ⁻¹' W.loop.trace)) {μ : Measure PlaneField} [IsProbabilityMeasure μ]
    (hreg : ∀ᵐ h ∂μ, NegativeRegularity h) (a b : ℝ)
    (hlaw : μ.map (fun h => (restrictField (sideWindow W .left) h, restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) fun _ => a).prod (gffLaw (sideWindow W .right) fun _ => b)) :
    ∃ ν : Measure PlaneField, IsProbabilityMeasure ν ∧ IsZBGFFExtOn (offWall W) ⊤ id ν ∧
      μ = ν.map fun T => T + wallShift W a b := by
  have hD := offWall_adm hW hp
  obtain ⟨U₁, U₂, a1, a2, h1, h2, hU⟩ := exists_two_slits hW.1 hp
  obtain ⟨ν, hν, hZ, -⟩ := Lib.N22_1.exists_plane_ambient_zb_law hD
  refine ⟨ν, hν, hZ, ?_⟩
  have hadd : Measurable fun T : PlaneField => T + wallShift W a b := Lib.N25_2.measurable_add_fld _
  set L := sideWindow W .left with hL
  set R := sideWindow W .right with hR
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld L) := standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld R) := standardBorelSpace_distOn _
  have hm : Measurable fun h : PlaneField => (restrictField L h, restrictField R h) :=
    (Lib.N2_3R.measurable_restrictField le_top).prodMk (Lib.N2_3R.measurable_restrictField le_top)
  refine P204.measure_eq_of_ae_injective hm
    (P := fun h => NegativeRegularity (restrictField U₁ h) ∧ NegativeRegularity (restrictField U₂ h)) ?_ ?_ ?_ ?_
  · filter_upwards [hreg] with h hh
    exact ⟨P204.negativeRegularity_restrict hh _, P204.negativeRegularity_restrict hh _⟩
  · have key : ∀ U : Window, ZBAdmissible U → offWall W ≤ U →
        ∀ᵐ T ∂ν, NegativeRegularity (restrictField U (T + wallShift W a b)) := by
      intro U hUa hle
      filter_upwards [P207.ae_ambient_zero_regular hUa hle (ext_restrict (U := U) hZ)] with T hT
      have e : restrictField U (T + wallShift W a b) = restrictDist U T + regular U (wallMean W a b) := by
        refine Lib.N25_2.fld_ext fun φ => ?_
        show _ = restrictDist U T φ + regular U _ φ
        rw [Lib.N25_2.restrictField_eq le_top, restrictDist_apply, restrictDist_apply,
          Lib.N25_2.regular_apply (locInt_wallMean W a b _)]
        show T _ + wallShift W a b _ = _
        rw [wallShift_apply, coe_testIncl le_top]
      rw [e]
      exact P207.negativeRegularity_add_bounded hT (locInt_wallMean W a b _)
        (add_nonneg (abs_nonneg a) (abs_nonneg b)) fun z _ => abs_wallMean W a b z
    have : Nonempty PlaneField := ⟨0⟩
    exact P202.ae_map_of hadd ((key U₁ a1 h1).and (key U₂ a2 h2))
  · intro h hh k hk he
    have hl : restrictField L h = restrictField L k := congrArg Prod.fst he
    have hr : restrictField R h = restrictField R k := congrArg Prod.snd he
    have hcl : IsClosed (pt ⁻¹' W.loop.trace) := (P209.isClosed_trace W.loop).preimage OnePoint.continuous_coe
    have hU' : ∀ U : Window, NegativeRegularity (restrictField U h) → NegativeRegularity (restrictField U k) →
        restrictField U h = restrictField U k := by
      intro U hUh hUk
      refine P200.U6_1c_removal_of U _ hcl (P204.smallCarpet_restrict hthin U) _ _ hUh hUk fun φ hφ => ?_
      rw [Lib.N25_2.restrictField_eq le_top, Lib.N25_2.restrictField_eq le_top, restrictDist_apply, restrictDist_apply]
      refine cover_eq hl hr _ ?_
      rw [coe_testIncl le_top, ← side_union hW]
      exact fun z hz => disjoint_left.1 hφ hz
    refine Lib.N25_2.fld_ext fun φ => cover_eq (hU' U₁ hh.1 hk.1) (hU' U₂ hh.2 hk.2) φ ?_
    rw [hU]; exact subset_univ _
  · rw [hlaw, Measure.map_map hm hadd]
    have hy := hZ.isZeroBoundaryGFF_restrictDist le_top
    have hpair := Lib.N79_1Pos.Frm.pair_law hD (side_union hW) (side_disjoint hW) hy
    have aL : ZBAdmissible L := P209.sideWindow_adm hW .left
    have aR : ZBAdmissible R := P209.sideWindow_adm hW .right
    have := P202.isProbability_gff aL 0
    have := P202.isProbability_gff aR 0
    rw [P203.gffLaw_eq_map_zero aL (P202.locInt_const a _), P203.gffLaw_eq_map_zero aR (P202.locInt_const b _),
      Measure.map_prod_map _ _ (Lib.N25_2.measurable_add_fld _) (Lib.N25_2.measurable_add_fld _)]
    have hLO : L ≤ offWall W := fun z hz => by
      show z ∈ (offWall W : Set ℂ); rw [side_union hW]; exact Or.inl hz
    have hRO : R ≤ offWall W := fun z hz => by
      show z ∈ (offWall W : Set ℂ); rw [side_union hW]; exact Or.inr hz
    have hq : Measurable fun T : PlaneField =>
        (restrictField L (restrictDist (offWall W) (id T)), restrictField R (restrictDist (offWall W) (id T))) :=
      ((Lib.N2_3R.measurable_restrictField hLO).comp (measurable_restrictDist _)).prodMk
        ((Lib.N2_3R.measurable_restrictField hRO).comp (measurable_restrictDist _))
    erw [← hpair]
    rw [Measure.map_map ((Lib.N25_2.measurable_add_fld _).prodMap (Lib.N25_2.measurable_add_fld _)) hq]
    congr 1
    funext T
    have e : ∀ S : Window, S ≤ offWall W → restrictField S (restrictDist (offWall W) T) = restrictField S T :=
      fun S hS => Lib.N25_2.fld_ext fun φ => by
        rw [Lib.N25_2.restrictField_eq hS, Lib.N25_2.restrictField_eq le_top, restrictDist_apply, restrictDist_apply,
          restrictDist_apply]
        congr 1
        refine TestFunction.ext fun z => ?_
        rw [coe_testIncl le_top, coe_testIncl hS, coe_testIncl le_top]
    refine Prod.ext ?_ ?_
    · show restrictField L (restrictDist (offWall W) T) + _ = restrictField L (T + wallShift W a b)
      rw [e L hLO, restrict_shift_side hW]; rfl
    · show restrictField R (restrictDist (offWall W) T) + _ = restrictField R (T + wallShift W a b)
      rw [e R hRO, restrict_shift_side hW]; rfl

#print axioms wall_ambient
end CriticalFK.P1069
