import CriticalFK.P104Arc
import CriticalFK.P104Cov

/-! P104: a disk with source and target is, up to an automorphism, a fixed measurable function of its canonical field and its split. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open MoT.For (diskSeed)
open S04 P91
open P88 (moved act autM autI)

/-- The disk with canonical field `c` and split `z`: the target is at `1`. -/
def model (γ : ℝ) (p : HField × S05.Split) : S05.MarkedD :=
  ((diskState γ (chg γ quantumStrip Complex.exp p.1),
    boundaryLabel (diskState γ (chg γ quantumStrip Complex.exp p.1)).2.2 1 (p.2.2 / S05.total p.2)), 1)

theorem measurable_model {γ : ℝ} (h : γ ≠ 2) : Measurable (model γ) := by
  have h1 : Measurable fun p : HField × S05.Split => diskState γ (chg γ quantumStrip Complex.exp p.1) :=
    (measurable_diskState h).comp ((measurable_chg γ S06O2.conf_exp).comp measurable_fst)
  have h2 : Measurable fun p : HField × S05.Split => p.2.2 / S05.total p.2 := by unfold S05.total; fun_prop
  refine (h1.prodMk ?_).prodMk measurable_const
  exact measurable_label.comp (h1.snd.snd.prodMk (measurable_const.prodMk h2))

theorem unit_eq {γ : ℝ} {d : S04.DiskState} {f : StripField} (h : d = diskState γ f) :
    S05.unitField γ d = chg γ dWin uncayley (ofStrip γ f) := by
  subst h
  show chg γ dWin (Complex.log ∘ uncayley) f = _
  exact (chg_comp γ S06P9.conf_log P88.conf_uncayley f).symm

variable {γ : ℝ} {d : S05.MarkedD} {f : StripField}

/-- The canonical field is an image of the half-plane field under an automorphism, which takes `1` to the target. -/
theorem canon_moved (hd : d.1.1 = diskState γ f) (hy : ‖d.2‖ = 1) :
    ∃ g : DiskAut, canonD γ d = moved γ g (ofStrip γ f) ∧ autMap g 1 = d.2 := by
  obtain ⟨g, h1, h2⟩ := back_aut hy (gs (area d) d.2) (gb (area d) d.2)
  refine ⟨g, ?_, h2⟩
  unfold canonD canon moved
  rw [unit_eq hd, chg_comp γ P88.conf_uncayley (conf_back hy _ _)]
  refine S03S2.chg_congr' γ (fun w hw => ?_) _
  show uncayley (back _ _ _ w) = uncayley (autMap g (S04.cayley w))
  rw [h1 w hw]

theorem ptsD : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]

theorem aut_onto (g : DiskAut) : ConfOnto (autMap g) dWin dWin :=
  ⟨(P88.conf_aut g).diff, (P88.conf_aut g).maps, (P88.conf_aut g).inj, fun w hw =>
    ⟨autMap (autI g) w, (P88.conf_aut _).maps hw, P88.autMap_autI g (P88.mem_disk.1 hw).le⟩⟩

/-- Marks are carried back by an automorphism. -/
theorem mark_aut (g : DiskAut) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    bdryMark dWin x = (bdryMark dWin (autMap g x)).comap (autMap g) ⊓ 𝓟 (points dWin) := by
  have hc : ∀ (k : DiskAut) {z : ℂ}, ‖z‖ ≤ 1 → ContinuousAt (autMap k) z := fun k z hz => cont_autMap k hz
  unfold bdryMark
  refine le_antisymm (le_inf ?_ inf_le_right) (le_inf ?_ inf_le_right)
  · rw [← tendsto_iff_comap]
    refine tendsto_inf.2 ⟨((hc g hx).tendsto).mono_left inf_le_left, ?_⟩
    exact (tendsto_principal_principal.2 (P88.conf_aut g).maps).mono_left inf_le_right
  · have h1 : Tendsto (autMap (autI g)) (𝓝 (autMap g x)) (𝓝 x) := by
      have := (hc (autI g) (P88.autMap_le g hx)).tendsto; rwa [P88.autI_autMap g hx] at this
    have h2 : Tendsto (fun z => autMap (autI g) (autMap g z)) (Filter.comap (autMap g) (𝓝 (autMap g x) ⊓ 𝓟 (points dWin)) ⊓ 𝓟 (points dWin)) (𝓝 x) :=
      h1.comp ((tendsto_comap.mono_left inf_le_left).mono_right inf_le_left)
    refine (tendsto_id'.1 (h2.congr' ?_))
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact P88.autI_autMap g (P88.mem_disk.1 hz).le

theorem supported (h : S04.Subcritical γ) (H : Fine γ (ofStrip γ f)) : S05.DiskDataSupported (diskState γ f) := by
  refine ⟨?_, ?_⟩
  · rw [state_area h H]
    exact measure_mono_null (compl_subset_compl.2 Metric.ball_subset_closedBall) (AM_ball _ _)
  · rw [state_len h H]; exact (LM_circle h H).2.1

/-- **The representation.** -/
theorem rep (h : S04.Subcritical γ) (hd : d.1.1 = diskState γ f) (H : Fine γ (ofStrip γ f)) (hx : ‖d.1.2‖ = 1) (hy : ‖d.2‖ = 1)
    (hne : d.1.2 ≠ d.2) {z : S05.Split} (h1 : (S04.arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ).toReal = z.1)
    (h2 : ((d.1.1.2.2 : Measure ℂ) univ).toReal = S05.total z) :
    GoodD d ∧ ∀ F : S05.MarkedD → ℝ≥0∞, S05.MarkInvariant γ F → F d = F (model γ (canonD γ d, z)) := by
  have hγ := P90.sub_mem h
  obtain ⟨g, hg, hg1⟩ := canon_moved hd hy
  set k := ofStrip γ f with hk
  have H' : Fine γ (moved γ g k) := H.onto hγ (act_onto g)
  have ha : area d = AM γ k := by show ((d.1.1.2.1 : FiniteMeasure ℂ) : Measure ℂ) = _; rw [hd]; exact state_area h H
  have hl : (d.1.1.2.2 : Measure ℂ) = LM γ k := by rw [hd]; exact state_len h H
  refine ⟨⟨hy, by rw [ha]; exact AM_ball _ _, by rw [ha]; exact AM_ne H⟩, fun F hF => ?_⟩
  set c := canonD γ d with hc
  set f' : StripField := chg γ quantumStrip Complex.exp c with hf'
  have hk' : ofStrip γ f' = moved γ g k := by rw [hf', hg]; exact S06P9.ofStrip_toStrip γ _
  have H1 : Fine γ (ofStrip γ f') := by rw [hk']; exact H'
  have ha' : ((diskState γ f').2.1 : Measure ℂ) = AM γ (moved γ g k) := by rw [state_area h H1, hk']
  have hl' : ((diskState γ f').2.2 : Measure ℂ) = LM γ (moved γ g k) := by rw [state_len h H1, hk']
  have hx' : ‖autMap (autI g) d.1.2‖ = 1 := P88.autMap_circle _ hx
  have hgx : autMap g (autMap (autI g) d.1.2) = d.1.2 := P88.autMap_autI g hx.le
  have hne' : autMap (autI g) d.1.2 ≠ 1 := fun h0 => hne (by rw [← hgx, h0, hg1])
  obtain ⟨p1, p2⟩ := LM_circle h H'
  have q0 : LM γ (moved γ g k) univ = (d.1.1.2.2 : Measure ℂ) univ := by
    rw [hl, ← LM_cov h H g, Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ]
  have q1 : (LM γ (moved γ g k) (initialArc (autMap (autI g) d.1.2) (turn (autMap (autI g) d.1.2) 1))).toReal = z.1 := by
    rw [← arc_mass g p2.1 hx' norm_one hne', LM_cov h H g, hgx, hg1, ← h1, hl]
    unfold arcMeasure; rw [Measure.restrict_apply_univ]
  have hs : boundaryLabel (LM γ (moved γ g k)) 1 (z.2 / S05.total z) = autMap (autI g) d.1.2 := by
    have := label_back p1 p2 hx' norm_one hne' q1 (b := z.2) (by rw [q0, h2]; rfl)
    rwa [q0, h2] at this
  have hm : model γ (c, z) = ((diskState γ f', autMap (autI g) d.1.2), 1) := by
    unfold model; simp only
    rw [← hf', hl', hs]
  rw [hm]
  refine hF d _ (autMap g) ?_ (supported h H1) (aut_onto g) (fun w hw => (cont_autMap g (mem_closedBall_zero_iff.1 hw)).continuousWithinAt) ?_ ?_ ?_
  · rw [hd]; exact supported h H
  · unfold S05.markedSurface Srf.pull
    have e1 : S05.unitField γ (diskState γ f') = chg γ dWin (autMap g) (S05.unitField γ d.1.1) := by
      rw [unit_eq rfl, unit_eq hd, hk', chg_comp γ P88.conf_uncayley (P88.conf_aut g)]
      unfold moved
      rw [chg_comp γ (P88.conf_act g) P88.conf_uncayley]
      refine S03S2.chg_congr' γ (fun w hw => ?_) _
      have hw1 : w ≠ 1 := P88.ne_one_of (P88.mem_disk.1 hw)
      show uncayley (autMap g (S04.cayley (uncayley w))) = uncayley (autMap g w)
      rw [P88.cayley_uncayley hw1]
    have e2 : (![bdryMark dWin (autMap (autI g) d.1.2), bdryMark dWin 1] : Fin 2 → Filter ℂ) =
        fun i => (![bdryMark dWin d.1.2, bdryMark dWin d.2] i).comap (autMap g) ⊓ 𝓟 (points dWin) := by
      funext i; fin_cases i
      · have := mark_aut g hx'.le; rw [hgx] at this; exact this
      · have := mark_aut g (x := 1) norm_one.le; rw [hg1] at this; exact this
    simp only
    rw [e1, e2]
  · show area d = ((diskState γ f').2.1 : Measure ℂ).map _
    rw [ha, ha', AM_cov h H g]
  · show (d.1.1.2.2 : Measure ℂ) = ((diskState γ f').2.2 : Measure ℂ).map _
    rw [hl, hl', LM_cov h H g]

end CriticalFK.P104
