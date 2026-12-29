import CriticalFK.P556Moved
import CriticalFK.P556Borel
import CriticalFK.P541Defs
import CriticalFK.P555Laws
import CriticalFK.P589Profiles
import CriticalFK.P589Surface

/-! P556: a reading of the germ at the origin, in the coordinate a (w - z), is a Borel function of the moved profiles, in
each of the charts `sphere` and `marks`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P556
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The comparison chart, from the chart g to the uniformized map. -/
def chartAt (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
  P589.forwardStage g (x.sphere ω).1 (primaryCoordinate x.primary ω j)

/-- The canonical sample with the charts read in g; the fields play no role. -/
def chartSample (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) : GermSample PalmSample :=
  ((0,Classical.arbitrary _),(fun j => ⟨chartAt g x ω j,(chartAt g x ω j).continuous⟩),fun j => x.primary.finite j ω)

theorem chartAt_symm (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (p : ST1.Sphere) :
    (chartAt g x ω j).symm p = surfaceMap g x ω j p :=
  congrArg (fun h : C(ST1.Sphere,ST1.Sphere) => h p) (P589.forwardStage_inverse g (x.sphere ω).1 _)

theorem chartSample_measurable (x : RawSurfaceData Ω) (hx : IsSurface .free x) :
    Measurable (chartSample .marks x) := by
  have hf : Measurable (fun ω => fun j => x.primary.finite j ω) := measurable_pi_iff.2 fun j => (hx.1.1.1.2.1 j).2.1
  refine measurable_const.prodMk ((measurable_pi_iff.2 fun j => ?_).prodMk hf)
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  have hs := (P589.surface_core .free x hx).2.2.1
  have hn := P48.measurable_normalizingMap.comp (hs.fst.snd.prodMk (measurable_const (a := z)))
  have he := continuous_eval.measurable.comp ((hx.2.1 j).1.prodMk hn)
  simpa [chartAt, P589.forwardStage, gaugeMap, S16.prescribedNormalization, Function.comp_def] using he

/-- Length profiles of the first unit, in the numbering of the germ record. -/
def lengthVec (v : SurfaceProfiles) (q : ℕ) : ℝ≥0∞ := if q % 2 = 0 then (v 0 (q/2)).2.1 else (v 0 (q/2)).2.2

theorem lengthVec_measurable : Measurable lengthVec := by
  refine Measurable.of_eval fun q => ?_
  have h : Measurable fun v : SurfaceProfiles => v 0 (q/2) := (measurable_pi_apply _).comp (measurable_pi_apply 0)
  unfold lengthVec
  split_ifs
  exacts [h.snd.fst, h.snd.snd]

variable {M : Type} [MeasurableSpace M]

/-- The germ record after a gauge, read from the profiles in the moved chart. -/
theorem profile_eq (μ : Measure (GermSample M)) (T : CostUnits) (y : ℕ → Σ k : ℕ, FiniteSample k) {s : GermSample M}
    {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} (hs : ∀ j p, s.2.1 j p = f j p) {g : AffineGauge} (hg : g.1 ≠ 0) (q : ℕ) :
    (germDataOf μ (T.length 0)).profile (regauge g s) q =
      lengthVec (profilesOf y (fun j => ⟨((P541.gaugeHomeo g).trans (f j)).symm,
        ((P541.gaugeHomeo g).trans (f j)).symm.continuous⟩) T) q := by
  have hv (j r k : ℕ) : (germArray (T.length 0) (regauge g s)).value j r k =
      (placedLength (fun j => ⟨((P541.gaugeHomeo g).trans (f j)).symm,
        ((P541.gaugeHomeo g).trans (f j)).symm.continuous⟩) (T.length 0)).value j r k := by
    have hc (p : ST1.Sphere) : (regauge g s).2.1 j p = ((P541.gaugeHomeo g).trans (f j)) p := by
      rw [regauge, ite_eq_right hg]
      change s.2.1 j (affineInverse g p) = f j (P541.gaugeHomeo g p)
      rw [hs, P541.affineInverse_eq]
    unfold S12.VariationalArray.value
    congr 1
    ext γ
    constructor
    · rintro ⟨h, hh, hγ⟩
      obtain rfl : (P541.gaugeHomeo g).trans (f j) = h := Homeomorph.ext fun p => (hc p).symm.trans (hh p)
      exact hγ
    · exact fun hγ => ⟨_, hc, hγ⟩
  change (if q % 2 = 0 then (germArray (T.length 0) (regauge g s)).lowerProfile (q/2)
    else (germArray (T.length 0) (regauge g s)).upperProfile (q/2)) = _
  unfold lengthVec S12.VariationalArray.lowerProfile S12.VariationalArray.upperProfile
  simp only [hv]
  rfl

/-- **A reading of the germ is one Borel function of the moved profiles**, for all places, directions and charts. -/
theorem germ_read (μ : Measure (GermSample PalmSample)) (T : CostUnits) {Φ : GermSample PalmSample → ℝ}
    (hΦ : ∀ n, @Measurable (GermSample PalmSample) ℝ ((germDataOf μ (T.length 0)).localProfileSigma 0 n) inferInstance Φ)
    {r : ℝ} (hr : 0 < r) : ∃ G : SurfaceProfiles → ℝ, Measurable G ∧
      ∀ (g : ReadChart) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) (s : GermSample PalmSample),
        (∀ j p, s.2.1 j p = chartAt g x ω j p) → ∀ (a z : ℂ), a ≠ 0 →
          Φ (regauge (recentering a z) s) = G (movedProfiles z a⁻¹ (Metric.closedBall 0 r) (surfaceProfiles g x T ω)) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨ψ, hψ, e⟩ := (hΦ n).exists_eq_measurable_comp
  refine ⟨fun v => ψ fun q => lengthVec v q.val, hψ.comp (Measurable.of_eval fun q =>
    (measurable_pi_apply q.val).comp lengthVec_measurable), fun g Ω _ x ω s hs a z ha => ?_⟩
  let B := P541.gaugeHomeo (recentering a z)
  have hB : ∀ w : ℂ, B (pt w) = pt (z + a⁻¹ * w) := P541.gaugeHomeo_recentering ha z
  have hm := moved_eq B hB (isCompact_closedBall (0:ℂ) r) (surfaceStage x ω) (surfaceMap g x ω)
    (fun j => ⟨(B.trans (chartAt g x ω j)).symm,(B.trans (chartAt g x ω j)).symm.continuous⟩)
    (fun j p => by
      change _ = B (B.symm ((chartAt g x ω j).symm p))
      rw [Homeomorph.apply_symm_apply, chartAt_symm]) T
  change Φ _ = ψ _
  rw [e]
  change ψ _ = ψ _
  congr 1
  funext q
  have hq : testSupport (q.val/2) ⊆ Metric.closedBall 0 r :=
    (q.2 : testSupport (q.val/2) ⊆ Metric.ball (0:ℂ) (1 / ((n:ℝ)+1))).trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hn.le))
  rw [surfaceProfiles, ← hm]
  refine (profile_eq μ T (surfaceStage x ω) hs (g := recentering a z) ha q.val).trans ?_
  unfold lengthVec restrictProfiles
  rw [supportCoordinate_exact _ _ hq]

/-- The reading at z uses only the profiles near z. -/
theorem moved_local (y : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (T : CostUnits) (z : ℂ) {b : ℂ}
    {r δ : ℝ} (h : ‖b‖ * r < δ) {K' : Set ℂ} (hK' : Metric.closedBall z δ ⊆ K') :
    movedProfiles z b (Metric.closedBall 0 r) (profilesOf y f T) =
      P705.readCompact z b (Metric.closedBall 0 r) K' (restrictProfiles K' (profilesOf y f T)) := by
  rw [moved_near (V := Metric.ball z δ) (K' := K') (isCompact_closedBall _ _) Metric.isOpen_ball
    (fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
      exact (mul_le_mul_of_nonneg_left hw (norm_nonneg b)).trans_lt h)
    (Metric.closure_ball_subset_closedBall.trans hK')]
  funext l q
  refine iSup_congr fun q' => iSup_congr fun _ => iSup_congr fun h3 => ?_
  rw [restrictProfiles, supportCoordinate_exact K' q' h3]

/-- Moving twice is moving once, if the second place lies well inside the set which is kept by the first move. -/
theorem moved_comp (y : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (T : CostUnits) (z p : ℂ) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) {r δ : ℝ} (h : ‖a⁻¹‖ * r < δ) {K : Set ℂ} (hK : IsCompact K)
    (hK' : Metric.closedBall p δ ⊆ K) :
    P705.readCompact p a⁻¹ (Metric.closedBall 0 r) K (movedProfiles z b K (profilesOf y f T)) =
      movedProfiles (z + b * p) (b * a⁻¹) (Metric.closedBall 0 r) (profilesOf y f T) := by
  let B := P541.gaugeHomeo (recentering b⁻¹ z)
  let C := P541.gaugeHomeo (recentering a p)
  have hB : ∀ w : ℂ, B (pt w) = pt (z + b * w) := fun w => by
    have := P541.gaugeHomeo_recentering (inv_ne_zero hb) z w
    rwa [inv_inv] at this
  have hC : ∀ w : ℂ, C (pt w) = pt (p + a⁻¹ * w) := P541.gaugeHomeo_recentering ha p
  have hc (D : ST1.Sphere ≃ₜ ST1.Sphere) : Continuous D.symm := D.symm.continuous
  let f' : ℕ → C(ST1.Sphere,ST1.Sphere) := fun j => (⟨B.symm,hc B⟩ : C(ST1.Sphere,ST1.Sphere)).comp (f j)
  let f'' : ℕ → C(ST1.Sphere,ST1.Sphere) := fun j => (⟨C.symm,hc C⟩ : C(ST1.Sphere,ST1.Sphere)).comp (f' j)
  have e1 := moved_eq B hB hK y f f' (fun j q => (B.apply_symm_apply (f j q)).symm) T
  have e2 := moved_eq C hC (isCompact_closedBall (0:ℂ) r) y f' f'' (fun j q => (C.apply_symm_apply (f' j q)).symm) T
  have e3 := moved_eq (C.trans B) (fun w => by
    change B (C (pt w)) = _
    rw [hC, hB]; congr 1; ring) (z := z + b * p) (a := b * a⁻¹) (isCompact_closedBall (0:ℂ) r) y f f'' (fun j q => by
      change f j q = B (C (C.symm (B.symm (f j q))))
      simp) T
  rw [← e1, ← moved_local y f' T p h hK', ← e2, e3]

/-- One Borel function of the profiles near z, for the actual reading at z. -/
theorem local_read (μ : Measure (GermSample PalmSample)) (T : CostUnits) {Φ : GermSample PalmSample → ℝ}
    (hΦ : ∀ n, @Measurable (GermSample PalmSample) ℝ ((germDataOf μ (T.length 0)).localProfileSigma 0 n) inferInstance Φ)
    {a : ℂ} (ha : a ≠ 0) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) {K' : Set ℂ} (hK' : Metric.closedBall z δ ⊆ K') :
    ∃ G : SurfaceProfiles → ℝ, Measurable G ∧ ∀ (g : ReadChart) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
      (ω : Ω), Φ (regauge (recentering a z) (chartSample g x ω)) = G (restrictProfiles K' (surfaceProfiles g x T ω)) := by
  have hn : 0 < ‖a⁻¹‖ := norm_pos_iff.2 (inv_ne_zero ha)
  obtain ⟨G, hG, h⟩ := germ_read μ T hΦ (r := δ / (2 * ‖a⁻¹‖)) (by positivity)
  refine ⟨G ∘ P705.readCompact z a⁻¹ (Metric.closedBall 0 (δ / (2 * ‖a⁻¹‖))) K',
    hG.comp (P705.readCompact_measurable _ _ _ _), fun g Ω _ x ω => ?_⟩
  rw [h g Ω x ω (chartSample g x ω) (fun _ _ => rfl) a z ha, surfaceProfiles, moved_local _ _ T z (δ := δ) (by
    have key : ∀ c : ℝ, 0 < c → c * (δ / (2 * c)) = δ / 2 := fun c hc => by field_simp
    rw [key _ hn]; linarith) hK']
  rfl

end CriticalFK.P556
