import CriticalFK.P475Rand
import CriticalFK.P157Node
import CriticalFK.P38CellContainment

/-! P475: **what holds at every node of the tree**, in terms of the children: charts up to the boundary, boundary loops, regions and cells of the
two-valued layer, and the layers in the charts of the children. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S07 (geometricMarks freshMarked CriticalBranch)
open S05 (rawCut MarkedD Geometry PinchDisk)

/-- The circle goes to the boundary of the region. -/
theorem cht_circle {U : Set ℂ} {F : ℂ → ℂ} (h : P112.Cht U F) : F '' Metric.sphere 0 1 = frontier U := by
  have ho : IsOpen U := h.uo
  rw [ho.frontier_eq, ← h.img, ← h.bij.image_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨⟨ζ, Metric.sphere_subset_closedBall hζ, rfl⟩, ?_⟩
    rintro ⟨z, hz, e⟩
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hne : z ≠ ζ := by rintro rfl; linarith
    set r := min (dist z ζ / 2) (1 - ‖z‖) with hr
    have hr0 : 0 < r := lt_min (half_pos (dist_pos.2 hne)) (by linarith)
    have hN : Metric.ball z r ⊆ Metric.ball 0 1 := fun w hw => by
      rw [mem_ball_zero_iff]
      have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      have h2 : ‖w - z‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hw
      linarith [min_le_right (dist z ζ / 2) (1 - ‖z‖)]
    have hO : IsOpen (F '' Metric.ball z r) :=
      QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball h.diff h.bij.injOn Metric.isOpen_ball hN
    have hc := h.cont ζ (Metric.sphere_subset_closedBall hζ)
    have h3 : ∀ᶠ w in 𝓝[Metric.closedBall 0 1] ζ, F w ∈ F '' Metric.ball z r :=
      hc (hO.mem_nhds (by rw [← e]; exact ⟨z, Metric.mem_ball_self hr0, rfl⟩))
    have h4 : ∀ᶠ w in 𝓝[Metric.ball 0 1] ζ, F w ∈ F '' Metric.ball z r := h3.filter_mono (nhdsWithin_mono _ Metric.ball_subset_closedBall)
    have h5 : ∀ᶠ w in 𝓝[Metric.ball (0 : ℂ) 1] ζ, w ∈ Metric.ball ζ (dist z ζ / 2) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos (dist_pos.2 hne)))
    have hcl : ζ ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall hζ
    have : (𝓝[Metric.ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨w, ⟨w', hw', e'⟩, h6, h7⟩ := (h4.and (h5.and self_mem_nhdsWithin)).exists
    obtain rfl := h.bij.injOn (hN hw') h7 e'
    have h8 : dist z ζ ≤ dist z w' + dist w' ζ := dist_triangle _ _ _
    have h9 : dist w' z < r := Metric.mem_ball.1 hw'
    have h10 : dist w' ζ < dist z ζ / 2 := Metric.mem_ball.1 h6
    rw [dist_comm z w'] at h8
    linarith [min_le_left (dist z ζ / 2) (1 - ‖z‖)]
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, hn⟩
    refine ⟨ζ, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun k => hn ⟨ζ, mem_ball_zero_iff.2 k, rfl⟩)), rfl⟩

/-- **The children of a branch in the field, and the cells of the layer.** -/
structure Kd (b : ℝ) (e : CriticalBranch) (J : Fld dWin) : Prop where
  conf : ∀ n ch, e.exploration.offspring n = some ch → MoT.Conf ch.chart dWin dWin
  cht : ∀ n ch, e.exploration.offspring n = some ch → P112.Cht (ch.chart '' points dWin) ch.chart
  img : ∀ n ch, e.exploration.offspring n = some ch → ch.image '' Icc 0 ch.perimeter = frontier (ch.chart '' points dWin)
  pos : ∀ n ch, e.exploration.offspring n = some ch → ch.positive = true → (ch.chart '' points dWin, cutConst b ch) ∈ Cells dWin (tv dWin b J)
  neg : ∀ n ch, e.exploration.offspring n = some ch → ch.positive = false →
    Inside dWin (wimg ch.chart) (tv dWin b J) (tv (wimg ch.chart) b (restrictField (wimg ch.chart) J))
  all : ∀ q ∈ Cells dWin (tv dWin b J), ∃ n ch, e.exploration.offspring n = some ch ∧ q.1 ⊆ ch.chart '' points dWin
  good : ∀ n ch, e.exploration.offspring n = some ch → GoodC ch.chart (cutConst b ch) J
  ins : ∀ q ∈ Cells dWin (tv dWin b J), closure q.1 ⊆ points dWin

variable {b u : ℝ} {d : S05.D} {J : Fld dWin}

theorem kid_img {n : ℕ} {ch : PinchDisk S05.D} (h : kid b d J u n = some ch) (hO : OK ch.disk) :
    ch.image '' Icc 0 ch.perimeter = ch.chart '' Metric.sphere 0 1 := by
  obtain ⟨s, hs, hl⟩ := hO.len
  have hr : ch.disk.2 ∈ S04.boundaryCircle := hO.root
  obtain ⟨x, hx, e⟩ := kid_raw h
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  have hp : ch.perimeter = ((ch.disk.1.2.2 : Measure ℂ) univ).toReal := by rw [e]; rfl
  have hp' : ch.perimeter = s := by rw [hp, hl.2.1, ENNReal.toReal_ofReal hs.le]
  have hpr : ∃ σ : Bool, ch.prime = fun q => S04.boundaryLabel (ch.disk.1.2.2 : Measure ℂ) ch.disk.2 ((if σ then q else -q) / ch.perimeter) := by
    rw [e]; exact ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ := hpr
  have : ch.image = ch.chart ∘ ch.prime := rfl
  rw [this, image_comp, hσ, P157.label_onto (by rw [hp']; exact hs) (by rw [hp']; exact hl) hr]

/-- The layers in the charts of the children. -/
theorem always_good (I : Inp) : Always fun b d u J => ∀ n ch, kid b d J u n = some ch → GoodC ch.chart (cutConst b ch) J := by
  intro ρ _ hρ μ _ hn b
  have hTV : P201.TV := ⟨I.tv.1, I.tv.2.1⟩
  have hP := level_prob b
  have hm := mkd_marks (hn.ok hρ)
  let D : ∀ n, Data n ((mkd μ).prod critLaw) := fun n => (exists_data I.map hm n).some
  have ms := sample_meas I.transport b
  have a1 : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), ∀ n, (Has n (signedSample b w) ↔ signedSample b w ∈ (D n).V) ∧
      ∀ x, rawCut 2 (signedSample b w).1 (signedSample b w).2 n = some x → cutConst b x = b + (D n).k (signedSample b w) ∧
        x.chart = (D n).C (signedSample b w) ∧ (D n).fld b w = pullAdd dWin x.chart (fun _ => 0) w.2 := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [ae_pull ms (sample_law I.transport b _ hm) (D n).spec, ae_pull ms (sample_law I.transport b _ hm) (D n).chart] with w h1 h2
    exact ⟨h1.1, fun x hx => ⟨(h1.2 x hx).1 b, h2 x hx, (h1.2 x hx).2.2 w.2⟩⟩
  have key : ∀ n b', ∀ᵐ w ∂(mkd μ).prod (levelLaw b), signedSample b w ∈ (D n).E b b' → GoodC ((D n).C (signedSample b w)) b' w.2 := fun n b' => by
    have hP' := level_prob b'
    have mK := (D n).mE b b'
    refine (ae_restrict_iff' (ms mK)).1 ?_
    have h := past_law I.transport I.fresh (κ := mkd μ) (m := id) measurable_id hm (by rw [Measure.map_id]) (D n) b b'
      (K := (D n).E b b') mK (fun q hq => hq)
    have hl : MeasurePreserving (fun w : MarkedD × Fld dWin => (signedSample b w, (D n).fld b w))
        (((mkd μ).prod (levelLaw b)).restrict (signedSample b ⁻¹' (D n).E b b'))
        ((((mkd μ).prod (levelLaw b)).restrict (signedSample b ⁻¹' (D n).E b b')).map (signedSample b) |>.prod (levelLaw b')) :=
      ⟨ms.prodMk ((D n).mfld I.transport b), h⟩
    refine random_good hTV (f := (D n).C) (D n).conf (D n).mch measurable_snd hl ?_
    filter_upwards [ae_restrict_of_ae a1, ae_restrict_mem (ms mK)] with w h1 h2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((h1 n).1.2 h2.1)
    obtain ⟨-, e2, e3⟩ := (h1 n).2 x hx
    rw [e3, e2]
  have a3 : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), ∀ n x, rawCut 2 (signedSample b w).1 (signedSample b w).2 n = some x →
      GoodC x.chart (cutConst b x) w.2 := by
    filter_upwards [a1, ae_all_iff.2 fun n => key n b, ae_all_iff.2 fun n => key n (b - 2 * heightGap),
      ae_all_iff.2 fun n => key n (b + 2 * heightGap)] with w h1 k1 k2 k3 n x hx
    obtain ⟨e1, e2, -⟩ := (h1 n).2 x hx
    have hV := (h1 n).1.1 (Option.isSome_iff_exists.2 ⟨x, hx⟩)
    rw [e2]
    rcases cutConst_cases b x with h | h | h
    · rw [h]; exact k1 n ⟨hV, by rw [← e1, h]⟩
    · rw [h]; exact k2 n ⟨hV, by rw [← e1, h]⟩
    · rw [h]; exact k3 n ⟨hV, by rw [← e1, h]⟩
  have m0 : Measurable fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin) :=
    (P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  filter_upwards [ae_pull m0 (fresh_map μ b) a3] with w hw n ch hc
  obtain ⟨x, hx, rfl⟩ := kid_raw hc
  exact hw n x hx

/-- The closures of the cells are inside the disk. -/
theorem ae_ins (h1 : P201.TV) (b : ℝ) : ∀ᵐ J ∂levelLaw b, ∀ q ∈ Cells dWin (tv dWin b J), closure q.1 ⊆ points dWin := by
  have hg := P201.gap_pos
  have h2 := (h1.2 dWin round_isDirichletDomain b (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1
  filter_upwards [P38.ae_cellsInside P465.dom_disk b h2] with J hJ
  rintro _ ⟨n, hn, rfl⟩ z hz
  have h3 : pt z ∈ closure (onSphere (cell dWin (tv dWin b J) n)) :=
    OnePoint.continuous_coe.closure_preimage_subset _ (closure_mono (subset_preimage_image _ _) hz)
  obtain ⟨w, hw, e⟩ := hJ n hn h3
  exact OnePoint.coe_injective e ▸ hw

/-- **All of this for almost all inputs near the critical disks.** -/
theorem always_kd (I : Inp) (hG : Q13_grid) : Always fun b d u J => Reg b d u J ∧ Kd b (branchInField (freshMarked d u) b J) J := by
  have hTV : P201.TV := ⟨I.tv.1, I.tv.2.1⟩
  have hi : Always fun b _ _ J => ∀ q ∈ Cells dWin (tv dWin b J), closure q.1 ⊆ points dWin := by
    intro ρ _ hρ μ _ hn b
    have := level_prob b
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_ins hTV b))
  intro ρ _ hρ μ _ hn b
  filter_upwards [(I.reg.and ((always_raw I hG).and ((always_good I).and hi))) ρ hρ μ hn b] with w ⟨R, K, G, hI⟩
  have hfine := (gm_fine R.ok R.frac R.good).1
  have hc : ∀ n ch, (branchInField (freshMarked w.1 w.2.1) b w.2.2).exploration.offspring n = some ch →
      MoT.Conf ch.chart dWin dWin ∧ P112.Cht (ch.chart '' points dWin) ch.chart := by
    intro n ch hc
    obtain ⟨x, hx, rfl⟩ := kid_raw hc
    obtain ⟨c1, -, rfl⟩ := P100.raw_iff.1 hx
    have h1 := c1.chart (ok_marks R.ok R.frac) hfine.fair
    have h2 : S05.IsComponentChart _ _ := ⟨h1.diff, h1.bij⟩
    have h3 := h2.2.image_eq
    refine ⟨P104.comp_conf h2 c1.sub, ?_⟩
    rw [P465.pts]
    exact h3.symm ▸ h1
  refine ⟨R, fun n ch h => (hc n ch h).1, fun n ch h => (hc n ch h).2, fun n ch h => ?_, fun n ch h hp => ?_, fun n ch h hp => ?_, fun q hq => ?_, G, hI⟩
  · rw [kid_img h (R.kids n ch h), cht_circle (hc n ch h).2]
  · obtain ⟨x, hx, rfl⟩ := kid_raw h
    exact K.pos n x hx hp
  · obtain ⟨x, hx, rfl⟩ := kid_raw h
    exact K.neg n x hx hp
  · obtain ⟨n, x, hx, h1⟩ := K.all q hq
    refine ⟨n, S05.pinchChild 2 (signedSample b (freshMarked w.1 w.2.1, w.2.2)).1 (signedSample b (freshMarked w.1 w.2.1, w.2.2)).2 x, ?_, h1⟩
    show (rawCut 2 _ _ n).map _ = _
    rw [hx]; rfl

end CriticalFK.P475
