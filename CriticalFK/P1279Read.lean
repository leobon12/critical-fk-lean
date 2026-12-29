import CriticalFK.P1279View

/-! P1279: a sample and its view in a ball. The normalized lift, the record and the two
integrands of the view are those of the sample. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205

theorem turns_eq {U : Window} {W : S10.Wall} {h : Fld U} (hB : S43.BoundedDisk (inner W)) {k : ℤ}
    (hk : ReadsAt U W h k) : turns U W h = k := by
  have h0 : ReadsAt U W h (turns U W h) :=
    (Nat.find_spec (turns_ex U W h)).resolve_right fun h' =>
      h' (Encodable.encode k) (by rw [dec_encode]; exact hk)
  have h1 := h0.2.1.unique hB hk.2.1
  have h2 : ((turns U W h : ℤ) : ℝ) * commonPeriod = k * commonPeriod := by linarith
  exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' h2

/-- The normalized lift is read in every ball which contains the bounded side. -/
theorem normal_local {U : Window} {n : ℕ} (hVU : fieldBall n ≤ U) {W : S10.Wall}
    (hB : S43.BoundedDisk (inner W)) (h : Fld U) (ν : Measure S10.Wall)
    (hr : ∃ k, Reads P1223.good n k
      (reduceField commonPeriod (restrictField (fieldBall n) h), W)) :
    vL n ((reduceField commonPeriod (restrictField (fieldBall n) h), ν), W) =
      restrictField (fieldBall n) (normal U W h) := by
  obtain ⟨k, hk⟩ := hr
  set J := reduceField commonPeriod (restrictField (fieldBall n) h) with hJ
  obtain ⟨m, hm⟩ := lift_periods J hJ.symm
  have hle : inner W ≤ fieldBall n := hk.1
  have h0 : ReadsAt (fieldBall n) W J.rep k := hk
  have h1 : restrictField (inner W) h =
      fieldHeightEquiv (inner W) (m * commonPeriod) (restrictField (inner W) J.rep) := by
    rw [← restrict_height hle, ← hm, P202.restrict_restrict hVU hle]
  have h2 : ReadsAt U W h (k - m) := by
    refine ⟨hle.trans hVU, ?_⟩
    rw [h1]
    convert h0.2.shift (m * commonPeriod) using 1
    push_cast; ring
  show fieldHeightEquiv (fieldBall n) (turns (fieldBall n) W J.rep * commonPeriod) J.rep =
    restrictField (fieldBall n) (fieldHeightEquiv U (turns U W h * commonPeriod) h)
  rw [turns_eq hB h0, turns_eq hB h2, restrict_height hVU, hm, fieldHeightEquiv_add]
  congr 2
  push_cast; ring

theorem measurable_cut {A : Set S10.Wall} (hA : MeasurableSet A) :
    Measurable fun ν : Measure S10.Wall => ν.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [Measure.restrict_apply hE]
  exact Measure.measurable_coe (hE.inter hA)

section Shows
variable {X : Type} [MeasurableSpace X] {U : Window} {n : ℕ}

/-- `v` is the view of the samples in the ball number `n`. -/
def Shows (M : Measure X) (v : X → View n) (W : X → S10.Wall) (L : X → Fld U)
    (S : X → WallSystem) : Prop :=
  ∀ᵐ x ∂M, (v x).2 = W x ∧ (v x).1.2 = (wallCounting (S x)).restrict (seen n) ∧
    ValidSystem false (S x) ∧ vL n (v x) = restrictField (fieldBall n) (L x) ∧
    inner (W x) ≤ fieldBall n

variable {M : Measure X} {v : X → View n} {W : X → S10.Wall} {L : X → Fld U} {S : X → WallSystem}
  {χ : ℕ → Window → PlaneTest}

theorem Shows.tame (h : Shows M v W L S) : (fun x => tame ((v x).2, (v x).1.2)) =ᵐ[M]
    fun x => (outside (W x) (wallCounting (S x))).restrict (seen n) := by
  filter_upwards [h] with x ⟨h1, h2, h3, _, _⟩
  rw [h1, h2, tame_eq h3]

theorem Shows.ext (h : Shows M v W L S) (hVU : fieldBall n ≤ U) (φ : Test (fieldBall n)) :
    (fun x => vExt χ n φ (v x)) =ᵐ[M]
      fun x => L x (asTest U φ) - inn χ (inner (W x)) (asTest U φ) (L x) := by
  filter_upwards [h] with x ⟨h1, _, _, h4, _⟩
  unfold vExt
  rw [h1, h4, ext_restrict χ hVU]

theorem Shows.lay (h : Shows M v W L S) (hVU : fieldBall n ≤ U) :
    (fun x => vLay n (v x)) =ᵐ[M] layerAt W L := by
  filter_upwards [h] with x ⟨h1, _, _, h4, h5⟩
  unfold vLay
  rw [h1, P202.firstLayer_of_le h5, h4]
  show twoValued _ _ _ _ (restrictField _ (restrictField _ _)) = _
  rw [P202.restrict_restrict hVU h5]
  rfl

theorem Shows.rec_le (h : Shows M v W L S) (hVU : fieldBall n ≤ U) :
    (vRec χ n).comap v ≤ eventuallyMeasurableSpace
      (extRecord χ W L fun x => wallCounting (S x)) (ae M) := by
  unfold vRec
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  refine sup_le (sup_le ?_ ?_) (iSup_le fun φ => ?_)
  · exact comap_le_ev (f' := W) (measurable_iff_comap_le.2 (le_sup_left.trans le_sup_left))
      (h.mono fun x hx => hx.1)
  · refine comap_le_ev (f' := fun x => (outside (W x) (wallCounting (S x))).restrict (seen n))
      ?_ h.tame
    exact (measurable_cut (measurableSet_seen n)).comp
      (measurable_iff_comap_le.2 (le_sup_right.trans le_sup_left))
  · refine comap_le_ev ?_ (h.ext hVU φ)
    exact measurable_iff_comap_le.2 ((le_iSup (fun ψ : Test U => MeasurableSpace.comap
      (fun x => L x ψ - inn χ (inner (W x)) ψ (L x)) inferInstance) (asTest U φ)).trans le_sup_right)

theorem Shows.recL_le (h : Shows M v W L S) (hVU : fieldBall n ≤ U) :
    (vRecL χ n).comap v ≤ eventuallyMeasurableSpace
      (layerRecord χ W L fun x => wallCounting (S x)) (ae M) := by
  unfold vRecL
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
  refine sup_le ((h.rec_le hVU).trans ?_) ?_
  · rintro E ⟨F, hF, he⟩
    exact ⟨F, (le_sup_left : extRecord χ W L _ ≤ layerRecord χ W L _) F hF, he⟩
  · exact comap_le_ev (measurable_iff_comap_le.2 le_sup_right) (h.lay hVU)

end Shows

/-! ### The integrands -/

/-- The character of the inner part. -/
def vF (χ : ℕ → Window → PlaneTest) (n : ℕ) (φ : PlaneTest) (z : View n) : ℂ :=
  cis (inn χ (inner z.2) (asTest (fieldBall n) φ) (vL n z))

def gB (φ : ℂ → ℝ) (W : S10.Wall) : ℂ :=
  charGaussian (innerDatum W * ∫ z in points (inner W), φ z) (greenCov (points (inner W)) φ φ)

def gC (φ : ℂ → ℝ) (W : S10.Wall) (A : Layer) : ℂ :=
  charGaussian (∫ z, layerMean (inner W) A z * φ z) (greenCov (points (inner W) \ A.trace) φ φ)

theorem measurable_vF {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (n : ℕ) (φ : PlaneTest) :
    Measurable (vF χ n φ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp
    (measurable_innU hχ (measurable_inner.comp measurable_snd) (measurable_vL n) _)

theorem norm_vF (χ : ℕ → Window → PlaneTest) (n : ℕ) (φ : PlaneTest) (z : View n) :
    ‖vF χ n φ z‖ ≤ 1 := (Lib.N27_1Fin.norm_cis_one _).le

theorem measurable_gB (φ : PlaneTest) : Measurable (gB φ) :=
  P201.charG_cont.measurable.comp ((measurable_innerDatum.mul
    (measurable_areaInt measurable_inner φ)).prodMk (measurable_gv measurable_inner φ))

theorem measurable_gC (φ : PlaneTest) : Measurable fun q : S10.Wall × Layer => gC φ q.1 q.2 := by
  have h1 : Measurable fun q : S10.Wall × Layer => inner q.1 := measurable_inner.comp measurable_fst
  exact P201.charG_cont.measurable.comp ((measurable_layerInt h1 measurable_snd φ).prodMk
    (measurable_gv (O := fun q : S10.Wall × Layer => P201.off (inner q.1) q.2)
      (P201.meas_off.comp (h1.prodMk measurable_snd)) φ))

theorem norm_gB {W : S10.Wall} (hW : Bornology.IsBounded (points (inner W))) (φ : PlaneTest) :
    ‖gB φ W‖ ≤ 1 := P201.norm_charG (gv_nonneg_plane hW φ)

theorem norm_gC {W : S10.Wall} (hW : Bornology.IsBounded (points (inner W))) (A : Layer)
    (φ : PlaneTest) : ‖gC φ W A‖ ≤ 1 :=
  P201.norm_charG (gv_nonneg_plane (O := P201.off (inner W) A) (hW.subset sdiff_subset) φ)

section Shows
variable {X : Type} [MeasurableSpace X] {U : Window} {n : ℕ}
  {M : Measure X} {v : X → View n} {W : X → S10.Wall} {L : X → Fld U} {S : X → WallSystem}

theorem Shows.vF (h : Shows M v W L S) (hVU : fieldBall n ≤ U) (χ : ℕ → Window → PlaneTest)
    {φ : PlaneTest} (hφ : tsupport φ ⊆ points (fieldBall n)) :
    (fun x => vF χ n φ (v x)) =ᵐ[M] fun x => cis (inn χ (inner (W x)) (asTest U φ) (L x)) := by
  filter_upwards [h] with x ⟨h1, _, _, h4, _⟩
  unfold P1279.vF
  rw [h1, h4, inn_restrict χ hVU, asTest_asTest hφ]

theorem Shows.gB (h : Shows M v W L S) (hb : ∀ᵐ x ∂M, Bornology.IsBounded (points (inner (W x))))
    (φ : PlaneTest) : (fun x => clip (gB φ (v x).2)) =ᵐ[M] fun x => gB φ (W x) := by
  filter_upwards [h, hb] with x ⟨h1, _⟩ h2
  rw [h1, clip_eq (norm_gB h2 φ)]

theorem Shows.gC (h : Shows M v W L S) (hVU : fieldBall n ≤ U)
    (hb : ∀ᵐ x ∂M, Bornology.IsBounded (points (inner (W x)))) (φ : PlaneTest) :
    (fun x => clip (gC φ (v x).2 (vLay n (v x)))) =ᵐ[M] fun x => gC φ (W x) (layerAt W L x) := by
  filter_upwards [h, hb, h.lay hVU] with x ⟨h1, _⟩ h2 h3
  rw [h1, h3, clip_eq (norm_gC h2 _ φ)]

end Shows

end CriticalFK.P1279
