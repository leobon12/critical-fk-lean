import CriticalFK.P1279Read

/-! P1279: the outside record of the sphere is, up to null sets, the increasing union of the
records of the balls. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205

/-- The walls outside, in one ball. -/
def outN (n : ℕ) (x : PalmSample) : Measure S10.Wall :=
  (outside x.2 (wallCounting x.1.2)).restrict (seen n)

/-- What the ball number `n` sees of the outside record of the sphere. -/
@[instance_reducible]
def ballRec (χ : ℕ → Window → PlaneTest) (n : ℕ) : MeasurableSpace PalmSample :=
  MeasurableSpace.comap Prod.snd inferInstance ⊔ MeasurableSpace.comap (outN n) inferInstance ⊔
  ⨆ φ : Test (fieldBall n), MeasurableSpace.comap (extPart χ (asTest ⊤ φ)) inferInstance

@[instance_reducible]
def ballRecL (χ : ℕ → Window → PlaneTest) (n : ℕ) : MeasurableSpace PalmSample :=
  ballRec χ n ⊔ MeasurableSpace.comap lay inferInstance

variable {χ : ℕ → Window → PlaneTest}

theorem ballRec_le (n : ℕ) : ballRec χ n ≤ outRec χ := by
  refine sup_le (sup_le wall_out.comap_le ?_) (iSup_le fun φ => (ext_out _).comap_le)
  exact ((measurable_cut (measurableSet_seen n)).comp nu_out).comap_le

theorem ballRecL_le (n : ℕ) : ballRecL χ n ≤ layRec χ :=
  sup_le ((ballRec_le n).trans out_le_lay) lay_lay.comap_le

theorem ballRec_mono : Monotone (ballRec χ) := by
  intro n m h
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (iSup_le fun φ => ?_)
  · have he : outN n = fun x => (outN m x).restrict (seen n) := by
      funext x
      exact (Measure.restrict_restrict_of_subset (seen_mono h)).symm
    rw [he]
    refine Measurable.comap_le ((measurable_cut (measurableSet_seen n)).comp ?_)
    exact measurable_iff_comap_le.2 (le_sup_right.trans le_sup_left)
  · have hs : tsupport φ ⊆ points (fieldBall m) := φ.tsupport_subset.trans (fieldBall_mono h)
    have he : asTest ⊤ φ = asTest ⊤ (asTest (fieldBall m) φ) := by
      rw [Lib.N2_3.coe_asTest φ hs]
    rw [he]
    exact (le_iSup (fun ψ : Test (fieldBall m) =>
      MeasurableSpace.comap (extPart χ (asTest ⊤ ψ)) inferInstance) (asTest (fieldBall m) φ)).trans
        le_sup_right

theorem ballRecL_mono : Monotone (ballRecL χ) := fun _ _ h => sup_le_sup_right (ballRec_mono h) _

/-- A loop which avoids the pole lies in a ball. -/
theorem exists_seen {W : S10.Wall} (hp : pole ∉ W.loop.trace) : ∃ n, W ∈ seen n := by
  have h1 : W.loop.trace ⊆ range (OnePoint.some : ℂ → Sph) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hp
    | coe z => exact ⟨z, rfl⟩
  have hc : IsCompact {z : ℂ | (OnePoint.some z : Sph) ∈ W.loop.trace} :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2
      (P170.trace_isCompact W.loop)
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := h1 hx
  exact ⟨z, Metric.ball_subset_ball (by linarith) (hr hx), rfl⟩

section
variable {M : Measure PalmSample}
  (hp : ∀ᵐ x ∂M, ∀ W, Occurs x.1.2 W → pole ∉ W.loop.trace)
include hp

/-- The walls outside are read in the balls together. -/
theorem outside_ev : MeasurableSpace.comap (fun x : PalmSample => outside x.2 (wallCounting x.1.2))
    inferInstance ≤ eventuallyMeasurableSpace (⨆ n, ballRec χ n) (ae M) := by
  let f' : PalmSample → Measure S10.Wall := fun x =>
    (outside x.2 (wallCounting x.1.2)).restrict (⋃ n, seen n)
  have hf : Measurable[⨆ n, ballRec χ n] f' := by
    refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ n, ballRec χ n) _ fun E hE => ?_
    have he : (fun x => f' x E) = fun x => ⨆ n, outN n x E := by
      funext x
      exact Measure.restrict_iUnion_apply_eq_iSup seen_mono.directed_le hE
    rw [he]
    refine Measurable.iSup fun n => ?_
    refine (Measure.measurable_coe hE).comp ?_
    exact measurable_iff_comap_le.2 ((le_sup_right.trans le_sup_left).trans
      (le_iSup (ballRec χ) n))
  refine comap_le_ev hf ?_
  filter_upwards [hp] with x hx
  refine (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 ?_)).symm
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans
    (P1139.wallCounting_zero fun W hW h => ?_).le) zero_le
  exact h (mem_iUnion.2 (exists_seen (hx W hW)))

theorem outRec_ev : outRec χ ≤ eventuallyMeasurableSpace (⨆ n, ballRec χ n) (ae M) := by
  refine sup_le (sup_le ?_ (outside_ev hp)) (iSup_le fun φ => ?_)
  · exact ((le_sup_left.trans le_sup_left).trans (le_iSup (ballRec χ) 0)).trans
      le_eventuallyMeasurableSpace
  · obtain ⟨n, hn⟩ := test_support_in_fieldBall φ
    have he : asTest ⊤ (asTest (fieldBall n) φ) = φ := by
      rw [Lib.N2_3.coe_asTest φ hn, Lib.N2_3.asTest_self]
    have h1 := (le_iSup (fun ψ : Test (fieldBall n) =>
      MeasurableSpace.comap (extPart χ (asTest ⊤ ψ)) inferInstance) (asTest (fieldBall n) φ)).trans
        (le_sup_right : _ ≤ ballRec χ n)
    rw [he] at h1
    exact (h1.trans (le_iSup (ballRec χ) n)).trans le_eventuallyMeasurableSpace

theorem layRec_ev : layRec χ ≤ eventuallyMeasurableSpace (⨆ n, ballRecL χ n) (ae M) := by
  refine sup_le ((outRec_ev hp).trans ?_) ?_
  · rintro E ⟨F, hF, he⟩
    exact ⟨F, (iSup_mono fun n => (le_sup_left : ballRec χ n ≤ ballRecL χ n)) F hF, he⟩
  · exact ((le_sup_right : _ ≤ ballRecL χ 0).trans (le_iSup (ballRecL χ) 0)).trans
      le_eventuallyMeasurableSpace

end

section
variable {M : Measure PalmSample} {n : ℕ} {v : PalmSample → View n}

/-- The record of the ball is read from the view. -/
theorem ballRec_ev (h : Shows M v Prod.snd sphereLift fun x => x.1.2) :
    ballRec χ n ≤ eventuallyMeasurableSpace ((vRec χ n).comap v) (ae M) := by
  have hv {T : Type} [MeasurableSpace T] {f : View n → T} (hf : Measurable[vRec χ n] f) :
      Measurable[(vRec χ n).comap v] fun x => f (v x) :=
    hf.comp (comap_measurable v)
  refine sup_le (sup_le ?_ ?_) (iSup_le fun φ => ?_)
  · exact comap_le_ev (hv (f := Prod.snd) (measurable_iff_comap_le.2
      (le_sup_left.trans le_sup_left))) (h.mono fun x hx => hx.1.symm)
  · exact comap_le_ev (hv (f := fun z => tame (z.2, z.1.2)) (measurable_iff_comap_le.2
      (le_sup_right.trans le_sup_left))) h.tame.symm
  · exact comap_le_ev (hv (f := vExt χ n φ) (measurable_iff_comap_le.2
      ((le_iSup (fun ψ => MeasurableSpace.comap (vExt χ n ψ) inferInstance) φ).trans
        le_sup_right))) (h.ext le_top φ).symm

theorem ballRecL_ev (h : Shows M v Prod.snd sphereLift fun x => x.1.2) :
    ballRecL χ n ≤ eventuallyMeasurableSpace ((vRecL χ n).comap v) (ae M) := by
  refine sup_le ((ballRec_ev h).trans ?_) ?_
  · rintro E ⟨F, hF, he⟩
    exact ⟨F, MeasurableSpace.comap_mono (le_sup_left : vRec χ n ≤ vRecL χ n) F hF, he⟩
  · have h1 : Measurable[vRecL χ n] (vLay n) := measurable_iff_comap_le.2 le_sup_right
    exact comap_le_ev (h1.comp (comap_measurable v)) (h.lay le_top).symm

end

end CriticalFK.P1279
