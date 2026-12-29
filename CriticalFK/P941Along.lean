import CriticalFK.P941Caps
import CriticalFK.P941Null
import CriticalFK.P937

/-! P941, part 10: almost every sample of the coupling gives a sphere as in `Fine` and disks as in `Track`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- What holds for almost every disk. -/
structure FineDisk (x : Core) : Prop where
  simple : x.2.IsSimpleDisjoint
  good : P47.CriticalGood x.1
  null : ∀ L ∈ Lp pWin x.2, S41.area 2 x.1 (flat L.trace) = 0

theorem fineDisk_ae (hp : E1_polar) (hc : E2_count) {l : ℝ} (hl : 0 < l) : ∀ᵐ x ∂coreLaw l, FineDisk x := by
  have := disk_sigma hl
  have h1 : ∀ᵐ x ∂coreLaw l, x.2.IsSimpleDisjoint := Measure.quasiMeasurePreserving_snd.ae (hc.2.2.1.mono fun _ h => h.1)
  have h2 : ∀ᵐ x ∂coreLaw l, P47.CriticalGood x.1 := Measure.quasiMeasurePreserving_fst.ae (P626.discLaw_good hl)
  filter_upwards [h1, h2, core_null hp hl] with x a b c
  refine ⟨a, b, fun L hL => ?_⟩
  have hp := Lp.pole hL
  obtain ⟨⟨i, rfl⟩, -⟩ := hL
  exact c i hp

/-- The loops of the sphere have area 0, if those of the disks have. -/
theorem null_of_disk {K : ℝ} {c : ℂ} {x : Core} {y : Ball} (S : Seen K c x y) (X : FineDisk x) (gy : P47.CriticalGood y.1) (hy : y.2.IsSimpleDisjoint)
    {L : Loop} (hL : L ∈ Lp deletedPlane y.2) (hd : L.trace ⊆ S43.disk (Real.exp K)) : S41.area 2 y.1 (flat L.trace) = 0 := by
  have hc := S.scale.1
  have h1 := X.null _ (seen_fwd S X.simple hy hL hd)
  have hB : flat L.trace ⊆ points (coreWin K) := fun z hz => by
    rw [P937.points_core]
    obtain ⟨w, hw, e⟩ := hd hz
    rw [show w = z from OnePoint.coe_injective e] at hw
    refine ⟨?_, mem_ball_zero_iff.1 hw⟩
    rintro (rfl : z = 0)
    exact zero_off hL.2.1 hz
  have mB : MeasurableSet (flat L.trace) := ((P170.trace_isCompact L).isClosed.preimage OnePoint.continuous_coe).measurableSet
  rw [mv_trace hc, P723.flat_mul, area_seen S X.good gy hB mB] at h1
  exact h1

variable {l K : ℕ → ℝ} {κ : Kernel Ball (ℕ → Core)} {S : ℕ → Set (Ball × (ℕ → Core))}

/-- What holds for almost every disk holds on the events. -/
theorem on_event (mS : ∀ j, MeasurableSet (S j))
    (hlaw : ∀ j, ((ballLaw ⊗ₘ κ).restrict (S j)).map (fun ω => ω.2 j) ≤ ENNReal.ofReal (l j ^ (-2 : ℝ)) • coreLaw (l j)) (j : ℕ) {P : Core → Prop}
    (h : ∀ᵐ x ∂coreLaw (l j), P x) : ∀ᵐ ω ∂ballLaw ⊗ₘ κ, ω ∈ S j → P (ω.2 j) :=
  (ae_restrict_iff' (mS j)).1 (ae_of_ae_map ((measurable_pi_apply j).comp measurable_snd).aemeasurable
    ((Measure.absolutelyContinuous_of_le (hlaw j)).ae_le (Measure.ae_smul_measure h _)))

/-- **Almost every sample.** -/
theorem sample_ae [IsMarkovKernel κ] (hE : E1_twoEnded) (hp : E1_polar) (hd : E2_deep) (hc : E2_count)
    (hU : ∀ᵐ y ∂ballLaw, Unbounded y.2 ∧ y.2.IsSimpleDisjoint) (hl : ∀ j, 0 < l j) (hK : Tendsto K atTop atTop) (mS : ∀ j, MeasurableSet (S j))
    (hlaw : ∀ j, ((ballLaw ⊗ₘ κ).restrict (S j)).map (fun ω => ω.2 j) ≤ ENNReal.ofReal (l j ^ (-2 : ℝ)) • coreLaw (l j))
    (hae : ∀ᵐ ω ∂ballLaw ⊗ₘ κ, (∀ j, ω ∈ S j → ∃ c, Seen (K j) c (ω.2 j) ω.1) ∧ (∀ᶠ j in atTop, ω ∈ S j) ∧
      Tendsto (fun j => mass 2 (ω.2 j).1) atTop (𝓝 (mass 2 ω.1.1))) :
    ∀ᵐ ω ∂ballLaw ⊗ₘ κ, Fine ω.1 ∧ ∃ c : ℕ → ℂ, ∀ j, ω ∈ S j → Track ω.1 (K j) (c j) (ω.2 j) := by
  have := plane_sigma hE
  have hB : SFinite ballLaw := inferInstanceAs (SFinite (twoEnded.prod S49.whole))
  have up : ∀ {P : Ball → Prop}, (∀ᵐ y ∂ballLaw, P y) → ∀ᵐ ω ∂ballLaw ⊗ₘ κ, P ω.1 := fun {P} h =>
    ae_of_ae_map measurable_fst.aemeasurable (by
      rw [show (ballLaw ⊗ₘ κ).map Prod.fst = ballLaw from Measure.fst_compProd _ _]; exact h)
  have h1 : ∀ᵐ y ∂ballLaw, P47.CriticalGood y.1 ∧ mass 2 y.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (P791.twoEnded_good.and (hE.2.2.2.1.mono fun _ h => h.2))
  have h2 := ae_all_iff.2 fun j => on_event mS hlaw j ((P937.disk_ae hd hc nested (hl j)).and (fineDisk_ae hp hc (hl j)))
  filter_upwards [hae, up hU, up h1, h2] with ω a b c d
  obtain ⟨a1, a2, -⟩ := a
  have hG := P937.goodBall_of_disks c.1 b.2 hK (T := fun j => ω ∈ S j) a2 fun j hj => ⟨a1 j hj, (d j hj).1⟩
  refine ⟨⟨b.2, c.1, fun L hL => ?_, c.2, b.1, hG.tiny⟩, ?_⟩
  · obtain ⟨j, hj, hw⟩ := (a2.and (window_ev (Lp.pole hL) hK)).exists
    obtain ⟨c', hc'⟩ := a1 j hj
    exact null_of_disk hc' (d j hj).2 c.1 b.2 hL hw
  · have : ∀ j, ∃ c', ω ∈ S j → Seen (K j) c' (ω.2 j) ω.1 := fun j => by
      by_cases hj : ω ∈ S j
      · obtain ⟨c', h⟩ := a1 j hj; exact ⟨c', fun _ => h⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose c' h' using this
    exact ⟨c', fun j hj => ⟨h' j hj, (d j hj).2.simple, (d j hj).2.good, (d j hj).2.null⟩⟩

/-- Almost every sphere. -/
theorem fine_ae (hC : Coupling) (hE : E1_twoEnded) (hp : E1_polar) (hd : E2_deep) (hc : E2_count)
    (hU : ∀ᵐ y ∂ballLaw, Unbounded y.2 ∧ y.2.IsSimpleDisjoint) : ∀ᵐ y ∂ballLaw, Fine y := by
  have := plane_sigma hE
  have hB : SFinite ballLaw := inferInstanceAs (SFinite (twoEnded.prod S49.whole))
  obtain ⟨l, K, κ, S, hκ, hl, -, hK, mS, hlaw, hae, -⟩ := hC
  have h3 := Measure.ae_ae_of_ae_compProd ((sample_ae hE hp hd hc hU hl hK mS hlaw hae).mono fun ω h => h.1)
  refine h3.mono fun y h => ?_
  obtain ⟨_, h⟩ := h.exists
  exact h

end CriticalFK.P941
