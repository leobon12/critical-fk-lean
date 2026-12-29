import CriticalFK.P231Point
import CriticalFK.P231Relative
import CriticalFK.P230Valid
import CriticalFK.P223LengthEq

/-! P231: one field read in two charts of one caller. If the charts differ by the
automorphism `A` and the fields by a constant on the caller, the two readings differ by `A`
and the constant, also across infinity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P231
open S11 P223
open S04 (DiskAut autMap)

variable {q q' : QuantumChart} {D : Window}

/-- **Uniqueness of a reading.** -/
theorem ext_offPole (hi : InjOn q.embed cB) {k T : Fld dWin}
    (e : restrictField (offPole q) k = restrictField (offPole q) T)
    (hk : ∀ z ∈ q.poles, NoPointPart k z) (hT : ∀ z ∈ q.poles, NoPointPart T z) : k = T := by
  have hle : offPole q ≤ dWin := fun z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have key : ∀ φ : Test dWin, tsupport φ ⊆ points (offPole q) → k φ = T φ := by
    intro φ hφ
    let ψ : Test (offPole q) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have h1 := congrArg (fun h : Fld (offPole q) => h ψ) e
    rw [S03F1.restrict_eval hle, S03F1.restrict_eval hle] at h1
    have h2 : asTest dWin (ψ : ℂ → ℝ) = φ := asTest_of φ fun _ => rfl
    rwa [h2] at h1
  refine S03S2.fext fun φ => ?_
  by_cases hp : q.poles = ∅
  · refine key φ (φ.tsupport_subset.trans fun z hz => ?_)
    rw [points_offPole, hp, sdiff_empty]; exact mem_D.2 (P88.mem_disk.1 hz)
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.2 hp
  have huniq : ∀ z ∈ q.poles, z = z₀ := fun z hz =>
    hi (D_cB hz.1) (D_cB hz₀.1) (hz.2.trans hz₀.2.symm)
  let η : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, by norm_num⟩
  have h1 := (hk z₀ hz₀ φ η η.contDiff η.hasCompactSupport).sub
    (hT z₀ hz₀ φ η η.contDiff η.hasCompactSupport)
  rw [sub_zero] at h1
  have h2 : Tendsto (fun _ : ℝ => k φ - T φ) (𝓝[>] 0) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨θ, hθ⟩ := exists_cut φ (χ := η) η.contDiff z₀ ε
    rw [asTest_of θ hθ]
    have h3 := key (φ - θ) ?_
    · rw [map_sub, map_sub] at h3; linarith
    -- the rest of the test keeps away from the pole
    intro z hz
    have hzφ : z ∈ tsupport φ := by
      refine closure_mono (fun w hw => ?_) hz
      rw [Function.mem_support] at hw ⊢
      intro h0
      refine hw ?_
      show φ w - θ w = 0
      rw [hθ, h0, mul_zero, sub_zero]
    rw [points_offPole]
    refine ⟨mem_D.2 (P88.mem_disk.1 (φ.tsupport_subset hzφ)), fun hzp => ?_⟩
    rw [huniq z hzp] at hz
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 (show z₀ ∈ closure (Function.support (φ - θ : Test dWin)) from hz)
      _ (Metric.ball_mem_nhds z₀ hε)
    refine hw2 ?_
    show φ w - θ w = 0
    rw [hθ, η.one_of_mem_closedBall, one_mul, sub_self]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε),
      inv_mul_le_iff₀ hε, mul_one]
    exact (by simpa [dist_eq_norm] using hw1 : ‖w - z₀‖ < ε).le
  have := tendsto_nhds_unique tendsto_const_nhds h2
  linarith

theorem coord_into (h : Fits q D) : Conf q.coord (offPole q) D := by
  have h1 := h.coord_conf
  refine ⟨h1.diff, h1.inj, fun z hz => ?_⟩
  rw [points_offPole, poles_closed] at hz
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 (show q.embed z ≠ OnePoint.infty from hz.2)
  have e : pt (q.coord z) = q.embed z := by unfold QuantumChart.coord; rw [← hu]; rfl
  exact h.mem_iff.1 (by rw [e]; exact mem_image_of_mem _ hz.1)

theorem pulls_off (h : Fits q D) (γ : ℝ) {U : Window} (hU : D ≤ U) {L : Fld U} {k : Fld dWin}
    (hp : q.Pulls (Q γ) L k) :
    restrictField (offPole q) k = chg γ (offPole q) q.coord (restrictField D L) := by
  have h1 := coord_into h
  have h1' : Conf q.coord (offPole q) U := ⟨h1.diff, h1.inj, fun z hz => hU (h1.maps hz)⟩
  rw [S03S2.chg_rest γ h1 hU]
  exact P11.pullAdd_of_relation (b := corr γ q.coord) h1' (h1'.corr_cont γ) hp.1

theorem coord_via {A : DiskAut} (hA : ChartsVia A q.embed q'.embed) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    q'.coord z = q.coord (autMap A z) := by
  unfold QuantumChart.coord; rw [hA.2.2 z (mem_closedBall_zero_iff.2 hz)]

theorem aut_off {A : DiskAut} (hA : ChartsVia A q.embed q'.embed) :
    Conf (autMap A) (offPole q') (offPole q) := by
  have hle : ∀ z ∈ points (offPole q'), z ∈ points dWin := fun z hz => by
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have h := P88.conf_aut A
  refine ⟨h.diff.mono hle, h.inj.mono hle, fun z hz => ?_⟩
  have h1 := P88.mem_disk.1 (hle z hz)
  rw [points_offPole, poles_closed] at hz ⊢
  refine ⟨mem_D.2 (P88.mem_disk.1 (h.maps (hle z (by rw [points_offPole, poles_closed]; exact hz)))), ?_⟩
  show q.embed _ ≠ pole
  rw [← hA.2.2 z (mem_closedBall_zero_iff.2 h1.le)]; exact hz.2

/-- **Two readings.** -/
theorem reading_eq (h : Fits q D) (h' : Fits q' D) {A : DiskAut}
    (hA : ChartsVia A q.embed q'.embed) (γ : ℝ) {U U' : Window} (hU : D ≤ U) (hU' : D ≤ U')
    {L : Fld U} {L' : Fld U'} {k k' : Fld dWin} {c : ℝ}
    (hp : q.Pulls (Q γ) L k) (hp' : q'.Pulls (Q γ) L' k')
    (e : restrictField D L' = shift (restrictField D L) c) :
    k' = shift (chg γ dWin (autMap A) k) c := by
  have hle : offPole q' ≤ dWin := fun z hz => by
    have hz : z ∈ points (offPole q') := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have hle1 : offPole q ≤ dWin := fun z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have ho := aut_off hA
  have hc := coord_into h
  have hc' := coord_into h'
  refine ext_offPole h'.2 ?_ hp'.2 fun z hz => ?_
  · rw [pulls_off h' γ hU' hp', e]
    have e1 : restrictField (offPole q') (shift (chg γ dWin (autMap A) k) c) =
        shift (restrictField (offPole q') (chg γ dWin (autMap A) k)) c :=
      Lib.N21_2.restrict_shift hle _ _
    rw [e1, S03S2.rest_chg γ (P88.conf_aut A) hle, ← S03S2.chg_rest γ ho hle1, pulls_off h γ hU hp,
      MoT.chg_comp γ hc ho]
    have e2 : chg γ (offPole q') q'.coord (shift (restrictField D L) c) =
        shift (chg γ (offPole q') q'.coord (restrictField D L)) c :=
      S03S2.chg_add γ hc' _ continuousOn_const
    rw [e2]
    congr 1
    refine S03S2.chg_congr' γ (fun z hz => ?_) _
    exact coord_via hA (P88.mem_disk.1 (hle hz)).le
  · have hz1 : z ∈ points dWin := P88.mem_disk.2 (mem_D.1 hz.1)
    refine P230.noPointPart_shift (noPoint_move A hz1 (hp.2 _ ⟨?_, ?_⟩)
      ((P88.conf_aut A).corr_cont γ)) c
    · exact mem_D.2 (P88.mem_disk.1 ((P88.conf_aut A).maps hz1))
    · rw [← hA.2.2 z (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz1).le)]; exact hz.2

end CriticalFK.P231
