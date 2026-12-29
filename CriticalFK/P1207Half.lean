import CriticalFK.P1207Pick
import CriticalFK.P1207Geometry
import CriticalFK.P202Lift

/-! One side of one root law, as an experiment on the original sample: in a
countable family of windows the marked wall is a function of the sample, and
the two records of `P1065.SideFresh` are pulled back by it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10 P801 P1018 P1065

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

/-- The marked wall `wall` on the event `B`, its lift and its two records. -/
structure Half (ρ : Measure WallSample) (s : Side) where
  B : Set WallSample
  wall : WallSample → S10.Wall
  K : WallSample → PlaneField
  gB : WallSample → PlaneField
  gC : WallSample → PlaneField
  OC : WallSample → Window
  κ : WallSample → ℕ → ℝ
  𝓑 : MeasurableSpace WallSample
  𝓒 : MeasurableSpace WallSample
  le : 𝓑 ≤ 𝓒
  leC : 𝓒 ≤ Prod.instMeasurableSpace
  genB : @MeasurableSpace.CountablyGenerated WallSample 𝓑
  genC : @MeasurableSpace.CountablyGenerated WallSample 𝓒
  mwall : Measurable[𝓑] wall
  mB : MeasurableSet[𝓑] B
  mK : @Measurable _ _ Prod.instMeasurableSpace _ K
  mgB : Measurable[𝓑] gB
  mgC : Measurable[𝓒] gC
  mOC : Measurable[𝓒] OC
  mκ : @Measurable _ _ Prod.instMeasurableSpace _ κ
  lift : ∀ x, IsRealLift x.1 (K x)
  condB : ∀ E, MeasurableSet[𝓑] E → E ⊆ B → ∀ φ : PlaneTest,
    (∫ x in E, cis (K x φ) ∂ρ) =
      ∫ x in E, charGaussian (gB x φ) (greenCov (points (sideWindow (wall x) s)) φ φ) ∂ρ
  condC : ∀ E, MeasurableSet[𝓒] E → E ⊆ B → ∀ φ : PlaneTest,
    (∫ x in E, cis (K x φ) ∂ρ) =
      ∫ x in E, charGaussian (gC x φ) (greenCov (points (OC x)) φ φ) ∂ρ
  occurs : ∀ x ∈ B, Occurs x.2 (wall x)
  trace : ∀ᵐ x ∂ρ, x ∈ B → ∀ c : ℝ, AngularTrace (K x) (sideChart (wall x) s) c →
    c = (wall x).datum s
  layer : ∀ᵐ x ∂ρ, x ∈ B → OC x = childWindow x.2 (wall x) s ∧
    volume (points (sideWindow (wall x) s) \ points (childWindow x.2 (wall x) s)) = 0 ∧
    ∀ n X, x.2 n = some X → DirectChild x.2 (wall x) s X →
      κ x n = (wall x).datum s + 2 * heightGap ∨ κ x n = (wall x).datum s - 2 * heightGap
  mean : ∀ᵐ x ∂ρ, x ∈ B → ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (wall x) s) →
    gB x φ = (wall x).datum s * mass φ ∧
    gC x φ = ∫ z, childValue x.2 (wall x) s (κ x) ((wall x).datum s) z * φ z

theorem default_not_large {ε : ℝ} (hε : 0 < ε) : defaultWall ∉ Large ε := by
  intro h
  have h1 : defaultWall.loop.trace.Subsingleton := by
    rw [show defaultWall.loop = ST3.loopOf (ContinuousMap.const _ (pt 0)) from rfl,
      ST3.trace_loopOf]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rfl
  have h2 : ε ≤ Metric.diam defaultWall.loop.trace := h
  rw [Metric.diam_subsingleton h1] at h2
  exact h2.not_gt hε

theorem diameter_pos {W : S10.Wall} (hW : W.Valid) : 0 < W.loop.diameter :=
  Metric.diam_pos (P209.simple_trace_nontrivial hW.1) (P209.isClosed_trace _).isCompact.isBounded

/-- Number `(q, N, k)`: the point `rp q`, the scale `1/(N+1)`, and `k` large walls
outside the side. -/
def Win (R : Set PalmSample) (outer : PalmSample → Measure S10.Wall) (s : Side)
    (i : ℕ × ℕ × ℕ) : Set PalmSample :=
  R ∩ {x | P209.rp i.1 ∈ x.2.side s ∧ x.2 ∈ Large (1 / ((i.2.1 : ℝ) + 1)) ∧
    outer x (Large (1 / ((i.2.1 : ℝ) + 1))) = i.2.2}

theorem measurableSet_win {𝓑 : MeasurableSpace PalmSample} {R : Set PalmSample}
    {outer : PalmSample → Measure S10.Wall} (hR : MeasurableSet[𝓑] R)
    (hW : Measurable[𝓑] (Prod.snd : PalmSample → S10.Wall)) (ho : Measurable[𝓑] outer)
    (s : Side) (i : ℕ × ℕ × ℕ) : MeasurableSet[𝓑] (Win R outer s i) := by
  have h1 : MeasurableSet[𝓑] {x : PalmSample | P209.rp i.1 ∈ x.2.side s} :=
    hW (P209.measurableSet_side _ s)
  have h2 : MeasurableSet[𝓑] {x : PalmSample | x.2 ∈ Large (1 / ((i.2.1 : ℝ) + 1))} :=
    hW (measurableSet_large _)
  have h3 : MeasurableSet[𝓑] {x : PalmSample |
      outer x (Large (1 / ((i.2.1 : ℝ) + 1))) = i.2.2} :=
    ((Measure.measurable_coe (measurableSet_large _)).comp ho) (measurableSet_singleton _)
  exact @MeasurableSet.inter _ 𝓑 _ _ hR (@MeasurableSet.inter _ 𝓑 _ _ h1
    (@MeasurableSet.inter _ 𝓑 _ _ h2 h3))

theorem scale_pos (N : ℕ) : 0 < 1 / ((N : ℝ) + 1) := by positivity

theorem win_default (R : Set PalmSample) (outer : PalmSample → Measure S10.Wall) (s : Side)
    (i : ℕ × ℕ × ℕ) (x : WallSample) : (x, defaultWall) ∉ Win R outer s i :=
  fun h => default_not_large (scale_pos _) h.2.2.1

section Select
variable {a : ST3.Sphere} {ρ : Measure WallSample} {s : Side} {R : Set PalmSample}
  {outer : PalmSample → Measure S10.Wall}

theorem win_unique (hv : ∀ᵐ x ∂ρ, ValidSystem false x.2)
    (hR : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ a ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s}))
    (i : ℕ × ℕ × ℕ) : ∀ᵐ x ∂ρ, ∀ n m, x ∈ Hit (Win R outer s i) n →
      x ∈ Hit (Win R outer s i) m → n = m := by
  filter_upwards [hv, (P208.ae_wallCampbell_iff ρ _).1 hR] with x hx h n m hn hm
  have key : ∀ n, x ∈ Hit (Win R outer s i) n → x.2 n = some (selectedWall x.2 n) ∧
      a ∉ (selectedWall x.2 n).side s ∧
      outCount x.2 (1 / ((i.2.1 : ℝ) + 1)) (selectedWall x.2 n) s = i.2.2 := by
    intro n hn
    have h1 := P203.occupied_selectedWall hn.1
    obtain ⟨h2, h3⟩ := h _ ⟨n, h1⟩
    refine ⟨h1, h2.1 hn.2.1, ?_⟩
    have h4 := hn.2.2.2.2
    rw [h3 hn.2.1, Measure.restrict_apply (measurableSet_large _)] at h4
    exact h4
  obtain ⟨n1, n2, n3⟩ := key n hn
  obtain ⟨m1, m2, m3⟩ := key m hm
  exact window_unique hx (scale_pos _) n1 m1 hn.2.2.2.1 hm.2.2.2.1 hn.2.2.1 hm.2.2.1 n2 m2
    (n3.trans m3.symm)

theorem win_cover (hv : ∀ᵐ x ∂ρ, ValidSystem false x.2)
    (hR : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ a ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s})) :
    ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → a ∉ W.side s →
      ∃ i, x ∈ hitSet (Win R outer s i) ∧ pick (Win R outer s i) x = W := by
  filter_upwards [hv, (P208.ae_wallCampbell_iff ρ _).1 hR,
    ae_all_iff.2 (win_unique hv hR)] with x hx h hu W hW ha
  have hWv := (hx.1 W hW).1
  obtain ⟨h2, h3⟩ := h W hW
  obtain ⟨q, hq⟩ := P209.exists_rp (P209.side_open hWv s) (P209.sides hWv s).connA.nonempty
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (diameter_pos hWv)
  obtain ⟨k, hk⟩ := outCount_nat hx (scale_pos N) hWv s
  obtain ⟨n, hn⟩ := hW
  have hs : selectedWall x.2 n = W := by simp [selectedWall, hn]
  have hit : x ∈ Hit (Win R outer s (q, N, k)) n := by
    refine ⟨by simp [hn], ?_⟩
    rw [hs]
    refine ⟨h2.2 ha, hq, hN.le, ?_⟩
    show outer (x, W) (Large (1 / ((N : ℝ) + 1))) = k
    rw [h3 (h2.2 ha), Measure.restrict_apply (measurableSet_large _)]
    exact hk
  exact ⟨(q, N, k), mem_iUnion.2 ⟨n, hit⟩, (pick_eq (hu _) hit).trans hs⟩
end Select

/-- What `P1065.SideFresh` says about a marked sample in the region. -/
def SideFacts (s : Side) (L gB gC : PalmSample → PlaneField) (OB OC : PalmSample → Window)
    (outer : PalmSample → Measure S10.Wall) (κ : PalmSample → ℕ → ℝ) (x : PalmSample) : Prop :=
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s} ∧
      IsRealLift x.1.1 (L x) ∧
      (∀ c : ℝ, AngularTrace (L x) (sideChart x.2 s) c → c = x.2.datum s) ∧
      OB x = sideWindow x.2 s ∧ OC x = childWindow x.1.2 x.2 s ∧
      volume (points (sideWindow x.2 s) \ points (childWindow x.1.2 x.2 s)) = 0 ∧
      (∀ n X, x.1.2 n = some X → DirectChild x.1.2 x.2 s X →
        κ x n = x.2.datum s + 2 * heightGap ∨ κ x n = x.2.datum s - 2 * heightGap) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow x.2 s) →
        gB x φ = x.2.datum s * mass φ ∧
        gC x φ = ∫ z, childValue x.1.2 x.2 s (κ x) (x.2.datum s) z * φ z

/-- `exists_half` with the two records given by a function, so that they are not
instances on the sample space. -/
theorem exists_half_of {a : ST3.Sphere} {ρ : Measure WallSample} [IsProbabilityMeasure ρ]
    (h : RootLaw a ρ) (s : Side) (𝔖 : Bool → MeasurableSpace PalmSample)
    {R : Set PalmSample} {L gB gC : PalmSample → PlaneField} {OB OC : PalmSample → Window}
    {outer : PalmSample → Measure S10.Wall} {κ : PalmSample → ℕ → ℝ}
    (hle : 𝔖 true ≤ 𝔖 false) (hW : Measurable[𝔖 true] (Prod.snd : PalmSample → S10.Wall))
    (ho : Measurable[𝔖 true] outer) (hκ : Measurable κ)
    (rB : PalmRecord (𝔖 true) (wallCampbell ρ) R L gB OB)
    (rC : PalmRecord (𝔖 false) (wallCampbell ρ) R L gC OC)
    (hae : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ a ∉ x.2.side s) ∧ (x ∈ R →
      SideFacts s L gB gC OB OC outer κ x)) :
    ∃ H : ℕ × ℕ × ℕ → Half ρ s,
      ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → a ∉ W.side s → ∃ i, x ∈ (H i).B ∧ (H i).wall x = W := by
  have hR : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ a ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s}) :=
    hae.mono fun x hx => ⟨hx.1, fun h => (hx.2 h).1⟩
  have hR' := (P208.ae_wallCampbell_iff ρ _).1 hae
  suffices key : ∀ i, ∃ H : Half ρ s, H.B = hitSet (Win R outer s i) ∧
      H.wall = pick (Win R outer s i) by
    choose H hB hw using key
    refine ⟨H, ?_⟩
    filter_upwards [win_cover h.valid hR] with x hx W hWo ha
    obtain ⟨i, h1, h2⟩ := hx W hWo ha
    exact ⟨i, (hB i).symm ▸ h1, by rw [hw i]; exact h2⟩
  intro i
  let F := Win R outer s i
  have hFB : MeasurableSet[𝔖 true] F := measurableSet_win rB.region hW ho s i
  have hF : MeasurableSet F := rB.le _ hFB
  have hu := win_unique h.valid hR i
  have hfin : wallCampbell ρ F < ∞ := mass_le hF hu
  have hm : Measurable (mark F) := (mark_embedding hF).measurable
  have hmem := mem_mark (win_default R outer s i)
  have hhit : hitSet F = mark F ⁻¹' F := Set.ext fun x => (hmem x).symm
  -- facts at the selected wall
  have hsel : ∀ᵐ x ∂ρ, x ∈ hitSet F →
      SideFacts s L gB gC OB OC outer κ (mark F x) := by
    filter_upwards [hR'] with x hx hB
    exact (hx _ (occurs_pick hB)).2 ((hmem x).2 hB).1
  have hrep : ∀ J : AuxiliaryField, IsRealLift J J.rep :=
    fun J => Lib.N21_2.reduce_rep commonPeriod_pos J
  let good : Set WallSample :=
    hitSet F ∩ {x | reduceField commonPeriod (L (mark F x)) = x.1}
  have hgood : MeasurableSet good := (measurableSet_hitSet hF).inter
    (measurableSet_eq_fun ((Lib.N21_2.measurable_reduce _).comp (rB.lm.comp hm)) measurable_fst)
  let K : WallSample → PlaneField := fun x => if x ∈ good then L (mark F x) else x.1.rep
  have hKL : ∀ᵐ x ∂ρ, x ∈ hitSet F → K x = L (mark F x) := by
    filter_upwards [hsel] with x hx hB
    exact if_pos ⟨hB, (hx hB).2.1⟩
  have cond : ∀ (j : Bool) {g : PalmSample → PlaneField}
      {O : PalmSample → Window}, PalmRecord (mX := Prod.instMeasurableSpace) (𝔖 j) (wallCampbell ρ) R L g O →
      MeasurableSet[𝔖 j] F → ∀ E, MeasurableSet[(𝔖 j).comap (mark F)] E → E ⊆ hitSet F →
      ∀ φ : PlaneTest, (∫ x in E, cis (K x φ) ∂ρ) =
        ∫ x in E, charGaussian (g (mark F x) φ) (greenCov (points (O (mark F x))) φ φ) ∂ρ := by
    rintro j g O r hFG _ ⟨E, hE, rfl⟩ hsub φ
    have hEm : MeasurableSet E := r.le _ hE
    have e : mark F ⁻¹' E = mark F ⁻¹' E ∩ hitSet F := (inter_eq_self_of_subset_left hsub).symm
    have h1 : (∫ x in mark F ⁻¹' E, cis (K x φ) ∂ρ) =
        ∫ x in mark F ⁻¹' E, cis (L (mark F x) φ) ∂ρ :=
      setIntegral_congr_ae (hm hEm) (hKL.mono fun x hx hE => by rw [hx (hsub hE)])
    rw [h1, e, integral_mark hF hu hEm (fun y => cis (L y φ)),
      integral_mark hF hu hEm (fun y => charGaussian (g y φ) (greenCov (points (O y)) φ φ))]
    exact r.cond _ (@MeasurableSet.inter _ (𝔖 j) _ _ hE hFG) (inter_subset_right.trans inter_subset_left)
      ((measure_mono inter_subset_right).trans_lt hfin) φ
  have hcm : ∀ j : Bool, Measurable[(𝔖 j).comap (mark F), 𝔖 j] (mark F) :=
    fun j => comap_measurable _
  refine ⟨{
    B := hitSet F
    wall := pick F
    K := K
    gB := gB ∘ mark F
    gC := gC ∘ mark F
    OC := OC ∘ mark F
    κ := κ ∘ mark F
    𝓑 := (𝔖 true).comap (mark F)
    𝓒 := (𝔖 false).comap (mark F)
    le := MeasurableSpace.comap_mono hle
    leC := (MeasurableSpace.comap_mono rC.le).trans hm.comap_le
    genB := @MeasurableSpace.CountablyGenerated.comap _ _ (𝔖 true) rB.generated _
    genC := @MeasurableSpace.CountablyGenerated.comap _ _ (𝔖 false) rC.generated _
    mwall := hW.comp (hcm true)
    mB := hhit ▸ hcm true hFB
    mK := Measurable.ite hgood (rB.lm.comp hm)
      ((Lib.N21_2.measurable_rep commonPeriod_pos).comp measurable_fst)
    mgB := rB.gm.comp (hcm true)
    mgC := rC.gm.comp (hcm false)
    mOC := rC.om.comp (hcm false)
    mκ := hκ.comp hm
    lift := fun x => ?_
    condB := fun E hE hsub φ => (cond true rB hFB E hE hsub φ).trans ?_
    condC := fun E hE hsub φ => cond false rC (hle _ hFB) E hE hsub φ
    occurs := fun x hx => occurs_pick hx
    trace := ?_
    layer := ?_
    mean := ?_ }, rfl, rfl⟩
  · by_cases hx : x ∈ good
    · show reduceField commonPeriod (K x) = x.1
      rw [show K x = L (mark F x) from if_pos hx]
      exact hx.2
    · show reduceField commonPeriod (K x) = x.1
      rw [show K x = x.1.rep from if_neg hx]
      exact hrep x.1
  · have hEm : MeasurableSet E := ((MeasurableSpace.comap_mono rB.le).trans hm.comap_le) _ hE
    refine setIntegral_congr_ae hEm ?_
    filter_upwards [hsel] with x hx hxE
    rw [(hx (hsub hxE)).2.2.2.1]
    rfl
  · filter_upwards [hsel, hKL] with x hx hk hB c hc
    rw [hk hB] at hc
    exact (hx hB).2.2.1 c hc
  · filter_upwards [hsel] with x hx hB
    exact ⟨(hx hB).2.2.2.2.1, (hx hB).2.2.2.2.2.1, (hx hB).2.2.2.2.2.2.1⟩
  · filter_upwards [hsel] with x hx hB φ hφ
    exact (hx hB).2.2.2.2.2.2.2 φ hφ

/-- Every one-sided freshness gives a countable family of experiments which
meets every occurring wall. -/
theorem exists_half {a : ST3.Sphere} {ρ : Measure WallSample} [IsProbabilityMeasure ρ]
    (h : RootLaw a ρ) (s : Side) : ∃ H : ℕ × ℕ × ℕ → Half ρ s,
      ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → a ∉ W.side s → ∃ i, x ∈ (H i).B ∧ (H i).wall x = W := by
  obtain ⟨𝓑, 𝓒, R, L, gB, gC, OB, OC, outer, κ, hle, hW, ho, hκ, rB, rC, hae⟩ := h.fresh s
  exact exists_half_of h s (fun j => if j then 𝓑 else 𝓒) hle hW ho hκ rB rC hae

end CriticalFK.P1207
