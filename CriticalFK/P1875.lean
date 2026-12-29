import CriticalFK.P1875Prob
import CriticalFK.P1875Place
import CriticalFK.P513Ordinary
import CriticalFK.H20Plan

/-! P1875: shortcuts with one local success law in all mark-free places (`H20.Gap6`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465

theorem free_disk {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hM : MarkFree (Metric.closedBall c (8 * ρ))) : FreeDisk (c - 10 * ρ) ρ 10 8 := by
  have hsub : (fun w : ℂ => c - 10 * ρ + ρ * w) '' Metric.closedBall 10 8 ⊆ Metric.closedBall c (8 * ρ) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have e : c - 10 * ρ + ρ * w - c = ρ * (w - 10) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hw hρ.le
  refine ⟨⟨isCompact_closedBall _ _, ?_, ?_⟩, ⟨(isCompact_closedBall _ _).image (by fun_prop), fun h => hM.2.1 (hsub h),
    fun h => hM.2.2 (hsub h)⟩⟩ <;> norm_num [dist_eq_norm]

/-- The transport of the small place to all mark-free places. -/
theorem able_of_sets {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω)
    [IsProbabilityMeasure (ordinaryFieldLaw x.val)] (hW : P705.WallsLocal) (hC' : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {r : CapShape} (hr : r.Geometry) (hr1 : r.scale = 1)
    {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) (c₁ : ℝ≥0) (a A' e : ℝ) {t p' : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (l : ℤ) {A : Set (S10.LocalAuxiliaryField big)} (hAm : MeasurableSet A)
    (hA : ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, P705.Enclosed (Metric.closedBall 10 (5 * t)) big (h, J) ↔ S10.localField big J ∈ A)
    {S : Fin r.bins → Set (S15.LocalPair big × PassageProfiles)} (hS : ∀ k, MeasurableSet (S k))
    (hgood : ∀ k, ∀ y ∈ S k, ∃ v, v.1 = k ∧ Good ξ D r C (net r) c₁ a A' e t y.1.1 y.2.2 v)
    (hp : ENNReal.ofReal p' ≤ ordinaryFieldLaw x.val (hits (ordinaryFields x.val) (S16.localFields big)
        (fun ω => P705.readTests (Metric.closedBall 10 (5 * t)) (ordinaryProfiles x.val ξ.val l ω.1)) Prod.snd A (⋃ k, S k)))
    {Q0 : Kernel (S15.LocalPair big) PassageProfiles} [IsMarkovKernel Q0]
    (hloc : ∀ᵐ ω ∂ordinaryFieldLaw x.val, P705.Enclosed (Metric.closedBall 10 (5 * t)) big (ordinaryFields x.val ω) →
      condDistrib (fun ω : OrdinaryFieldSample Ω => P705.readTests (Metric.closedBall 10 (5 * t)) (ordinaryProfiles x.val ξ.val l ω.1))
        (ordinaryFields x.val) (ordinaryFieldLaw x.val) (ordinaryFields x.val ω) = Q0 (S16.localFields big (ordinaryFields x.val ω)))
    (hall : ∀ (z a : ℂ), a ≠ 0 → FreeDisk z a 10 8 → ∀ᵐ ω ∂ordinaryFieldLaw x.val,
      P705.Enclosed (Metric.closedBall 10 (5 * t)) big (zoomFields z a (((l:ℝ) - (0:ℤ)) * Real.log 2) (ordinaryFields x.val ω)) →
      condDistrib (fun ω : OrdinaryFieldSample Ω => P705.readMoved z a (Metric.closedBall 10 (5 * t))
          (ENNReal.ofReal (S18.weight ξ.val (l - 0))) (ordinaryProfiles x.val ξ.val 0 ω.1)) (ordinaryFields x.val)
          (ordinaryFieldLaw x.val) (ordinaryFields x.val ω) =
        Q0 (S16.localFields big (zoomFields z a (((l:ℝ) - (0:ℤ)) * Real.log 2) (ordinaryFields x.val ω)))) :
    Able x.val ξ D c₁ (shrink r t) a A' e p' l := by
  have hx := x.2.1
  have hf := P545.ordinaryFields_measurable hx
  have := P206.auxiliary_standardBorel
  obtain ⟨hKm, hK⟩ := P513.OrdinaryGivenFields_of Ω x.val hx
  have hSm : MeasurableSet (⋃ k, S k) := .iUnion hS
  have hprof (i : ℤ) : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x.val ξ.val i ω.1 :=
    (P545.ordinaryProfiles_measurable hx ξ.val i).comp measurable_fst
  have hchance : Measurable (chance Q0 Prod.snd A (⋃ k, S k)) := chance_measurable measurable_snd hAm hSm
  refine ⟨fun v => chance Q0 Prod.snd A (⋃ k, S k) (back v), hchance.comp back_measurable, fun v => chance_le _ _ _ _, ?_, ?_⟩
  · -- the mean in the prototype place
    have hl := P589.localFields_measurable big
    have hg := (P705.readTests_measurable (Metric.closedBall 10 (5 * t))).comp (hprof l)
    have h1 := given_hits (ordinaryFieldLaw x.val) hf (ordinaryGivenFields x.val) hK hl hg measurable_snd hAm (Q := Q0)
      (by filter_upwards [hloc, aux_ae hC' hU hx hA] with ω h1 h2 h3; exact h1 ((h2 _).2 h3)) hSm .univ (ae_of_all _ fun _ => trivial)
    have hz (F : FieldPair) : back (S15.zoomPair nest 10 1 0 F.1 F.2) = S16.localFields big F := by
      rw [back_zoom 10 one_pos 0 F]
      congr 1
      have : (10:ℂ) - 10 * ((1:ℝ):ℂ) = 0 := by norm_num
      rw [this, Complex.ofReal_one, P701.zoom_id]
      exact Prod.ext (P701.shift_zero' _) rfl
    have hm : MeasurableSet (hits (ordinaryFields x.val) (S16.localFields big)
        (fun ω => P705.readTests (Metric.closedBall 10 (5 * t)) (ordinaryProfiles x.val ξ.val l ω.1)) Prod.snd A (⋃ k, S k)) :=
      (hAm.preimage (measurable_snd.comp (hl.comp hf))).inter (hSm.preimage ((hl.comp hf).prodMk hg))
    refine hp.trans ?_
    rw [← mean_hits (ordinaryFieldLaw x.val) hf (ordinaryGivenFields x.val) hK hm]
    refine (lintegral_congr_ae ?_).le
    filter_upwards [h1] with F h
    simp only [univ_inter] at h
    rw [hz]; exact h
  · intro s hs hsl hM
    subst hsl
    have hρ : ((s.radius : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have h0 := hall (s.center - 10 * s.radius) s.radius hρ (free_disk hs hM)
    simp only [Int.cast_zero, sub_zero] at h0
    set z := s.center - 10 * s.radius
    have hZ := P705.zoomFields_measurable hW z hρ (s.label * Real.log 2)
    have hl := (P589.localFields_measurable big).comp hZ
    have hg := (P705.readMoved_measurable z s.radius (Metric.closedBall 10 (5 * t)) (ENNReal.ofReal (S18.weight ξ.val s.label))).comp
      (hprof 0)
    -- a Borel conull set for the metric and the comparison
    obtain ⟨N, hNs, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1
      ((field_ae hx (cell_metric hD hx hr z hs ht (s.label * Real.log 2)
        (fun i w hw => place_chart hs hM ht ht1 (cell_band hr hr1 i hw)))).and
        (field_ae hx (hx.2.2.2.2.2.2.2.2.1.mono fun ω h => (h 0).2.2))))
    refine ⟨fun k => Nᶜ ∩ hits (ordinaryFields x.val) (S16.localFields big ∘ zoomFields z s.radius (s.label * Real.log 2))
      (fun ω => P705.readMoved z s.radius (Metric.closedBall 10 (5 * t)) (ENNReal.ofReal (S18.weight ξ.val s.label))
        (ordinaryProfiles x.val ξ.val 0 ω.1)) Prod.snd A (S k), fun k => ?_, ?_, fun k ω hω => ?_⟩
    · exact hN.compl.inter ((hAm.preimage (measurable_snd.comp (hl.comp hf))).inter ((hS k).preimage ((hl.comp hf).prodMk hg)))
    · have h1 := given_hits (ordinaryFieldLaw x.val) hf (ordinaryGivenFields x.val) hK hl hg measurable_snd hAm (Q := Q0)
        (by filter_upwards [h0, zoom_walls hW hC' hU hx hA z hρ (s.label * Real.log 2)] with ω h1 h2 h3; exact h1 (h2.2 h3))
        hSm hN.compl (measure_eq_zero_iff_ae_notMem.1 hN0)
      have hun : (⋃ k, Nᶜ ∩ hits (ordinaryFields x.val) (S16.localFields big ∘ zoomFields z s.radius (s.label * Real.log 2))
          (fun ω => P705.readMoved z s.radius (Metric.closedBall 10 (5 * t)) (ENNReal.ofReal (S18.weight ξ.val s.label))
            (ordinaryProfiles x.val ξ.val 0 ω.1)) Prod.snd A (S k)) =
          Nᶜ ∩ hits (ordinaryFields x.val) (S16.localFields big ∘ zoomFields z s.radius (s.label * Real.log 2))
          (fun ω => P705.readMoved z s.radius (Metric.closedBall 10 (5 * t)) (ENNReal.ofReal (S18.weight ξ.val s.label))
            (ordinaryProfiles x.val ξ.val 0 ω.1)) Prod.snd A (⋃ k, S k) := by
        ext ω; simp [hits]
      filter_upwards [h1] with F h
      rw [back_zoom s.center hs]; exact (congrArg _ hun).trans h
    · obtain ⟨hωN, -, hωS⟩ := hω
      have hb := not_not.1 fun h => hωN (hNs h)
      obtain ⟨v, rfl, hv⟩ := hgood k _ hωS
      exact placed_of_good hx.2.2.1 hr hr1 hC ht ht1 (by linarith) hs hM hb.2 hb.1 hv

/-- Gap 6 from the locality of the kernels (`P705.CompactLocality`: the kernel is a function of the two fields on U alone). -/
theorem Gap6_of_locality (hL : P705.CompactLocality) (hcomp : I01.OrdinarySurfaceCompanion) (hconv : I01.U8_2_conversion_actual)
    (h87 : I01.P8_7_actual) (h6 : S10.P6_1) (hU : S10.U6_1b) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (hX : I01.WholeWallExhaustion) : CriticalFK.H20.Gap6 := by
  intro ξ D hD Ω _ _ x hsmall c₁ d δ p hd hδ hdδ hp hp1
  have hext := P565.OrdinaryFieldExtension_repaired_of hC hU
  have : IsProbabilityMeasure (ordinaryFieldLaw x.val) := (hext Ω x.val x.2.1).2.2.1.2.1
  have hW := P705.WallsLocal_of h6
  obtain ⟨a, A', ha, haA, hnear⟩ := exists_near hext hD x c₁ hd hδ hdδ hp hp1
  obtain ⟨t, p', ht, ht1, hp', hwall⟩ := hsmall (p / 4) (by positivity)
  refine ⟨a, A', ha, haA, fun e he => ?_⟩
  obtain ⟨r, C, hr, hr1, hCr, hl⟩ := hnear e he
  refine ⟨shrink r t, p', shrink_geometry hr hr1 ht ht1, hp', fun l hlp => ?_⟩
  obtain ⟨E, hE, hEp, hEg⟩ := hl l hlp
  have hK : IsCompact (Metric.closedBall (10:ℂ) (5 * t)) := isCompact_closedBall _ _
  obtain ⟨A, hAm, hA⟩ := local_borel hW hK big
  obtain ⟨Q0, _, hloc, hall⟩ := one_kernel hL hcomp hconv h87 h6 hC h9 hX x ξ.val l hK
  obtain ⟨S, hS, hgood, hSp⟩ := exists_sets hD x hr hr1 hCr c₁ a A' e ht ht1 l hEg (hwall l E hE hEp)
    ((aux_ae hC hU x.2.1 hA).mono fun ω h => h _)
  exact able_of_sets x hW hC hU hD hr hr1 hCr c₁ a A' e ht ht1 l hAm hA hS hgood hSp hloc hall

/-- **Gap 6.** All hypotheses but `P545.Gap1` are named earlier steps. -/
theorem Gap6_of (hw : CriticalFK.P545.Gap1) (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion)
    (hconv : CriticalFK.I01.U8_2_conversion_actual) (h87 : CriticalFK.I01.P8_7_actual) (h6 : CriticalFK.S10.P6_1)
    (hU : CriticalFK.S10.U6_1b) (hh : CriticalFK.S10.U6_1h) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (hX : CriticalFK.I01.WholeWallExhaustion) :
    CriticalFK.H20.Gap6 :=
  Gap6_of_locality (P705.CompactLocality_of hw hC hU hh hcomp h87) hcomp hconv h87 h6 hU hC h9 hX

#print axioms Gap6_of
end CriticalFK.P1875
