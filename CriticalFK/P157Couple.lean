import CriticalFK.P107Root
import CriticalFK.P88Fields
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P157: a copy of a coupling, with its kernel; two disks of the same class differ by an
automorphism which is a measurable function of both. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 P107

/-- As `AllChargeCovariance.Plane.exists_copy`, with the kernel. -/
theorem copy_kernel {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {X : Ω → α} {X' : Ω' → α} {Y : Ω' → β} (hX : Measurable X) (hX' : Measurable X')
    (hY : Measurable Y) (hlaw : P.map X = P'.map X') :
    ∃ κ : Kernel Ω β, IsMarkovKernel κ ∧
      (P ⊗ₘ κ).map (fun q => (X q.1, q.2)) = P'.map (fun ω' => (X' ω', Y ω')) := by
  let κ : Kernel Ω β := (condDistrib Y X' P').comap X hX
  have hκ : IsMarkovKernel κ := by simp only [κ]; infer_instance
  refine ⟨κ, hκ, ?_⟩
  have hm : Measurable fun p : Ω × β => (X p.1, p.2) := (hX.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_prod (fun {s t} hs ht => ?_)
  rw [Measure.map_apply hm (hs.prod ht), Measure.map_apply (hX'.prodMk hY) (hs.prod ht)]
  have h1 : (fun p : Ω × β => (X p.1, p.2)) ⁻¹' (s ×ˢ t) = (X ⁻¹' s) ×ˢ t := by ext; simp
  have h2 : (fun ω => (X' ω, Y ω)) ⁻¹' (s ×ˢ t) = X' ⁻¹' s ∩ Y ⁻¹' t := by ext; simp
  rw [h1, h2, Measure.compProd_apply_prod (hX hs) ht, ← setLIntegral_preimage_condDistrib hX' hY.aemeasurable ht hs]
  simp only [κ, Kernel.comap_apply]
  rw [← setLIntegral_map hs ((condDistrib Y X' P').measurable_coe ht) hX,
    ← setLIntegral_map hs ((condDistrib Y X' P').measurable_coe ht) hX', hlaw]

/-- The field of the representative (inside `P107.root_equiv`). -/
lemma rep_field {γ : ℝ} {d : S05.D} (h : Ok d) :
    S05.unitField γ (rep γ d).1 = chg γ dWin (autMap (G d)) (S05.unitField γ d.1) := by
  have hx : P104.mk1 d.2 = d.2 := P104.mk1_eq h.1.1
  obtain ⟨g1, -⟩ := G_spec d
  rw [hx] at g1
  show chg γ dWin (Complex.log ∘ uncayley) (chg γ quantumStrip Complex.exp _) = _
  rw [chg_comp γ S06O2.conf_exp (S06P9.conf_log.comp P88.conf_uncayley)]
  unfold P104.canon
  rw [hx, chg_comp γ (P104.conf_back h.1.1 _ _) (S06O2.conf_exp.comp (S06P9.conf_log.comp P88.conf_uncayley))]
  refine S03S2.chg_congr' γ (fun w hw => ?_) _
  have hu : uncayley w ∈ points hWin := P88.conf_uncayley.maps hw
  have hu0 : uncayley w ≠ 0 := fun k => by
    have h0 : 0 < (uncayley w).im := hu
    rw [k] at h0; simp at h0
  show P104.back _ _ _ (Complex.exp (Complex.log (uncayley w))) = _
  rw [Complex.exp_log hu0, g1 _ hu, P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hw))]

/-- The automorphism from the second disk to the first. -/
def mv (p : S05.D × S05.D) (z : ℂ) : ℂ := autMap (G p.1) (autMap (P88.autI (G p.2)) z)

lemma mvA : Measurable fun p : S05.D × S05.D => G p.1 := measurable_G.comp measurable_fst
lemma mvB : Measurable fun p : S05.D × S05.D => G p.2 := measurable_G.comp measurable_snd
lemma mvC : Measurable fun p : S05.D × S05.D => P88.autI (G p.2) := measurable_I.comp mvB
lemma mvD (z : ℂ) : Measurable fun p : S05.D × S05.D => (P88.autI (G p.2), z) := mvC.prodMk measurable_const
lemma mvE (z : ℂ) : Measurable ((fun q : DiskAut × ℂ => autMap q.1 q.2) ∘ fun p : S05.D × S05.D =>
    (P88.autI (G p.2), z)) := P88.measurable_autMap2.comp (mvD z)
lemma mvF (z : ℂ) : Measurable fun p : S05.D × S05.D => (G p.1, ((fun q : DiskAut × ℂ => autMap q.1 q.2) ∘
    fun p : S05.D × S05.D => (P88.autI (G p.2), z)) p) := mvA.prodMk (mvE z)
lemma mvG (z : ℂ) : Measurable ((fun q : DiskAut × ℂ => autMap q.1 q.2) ∘ fun p : S05.D × S05.D =>
    (G p.1, ((fun q : DiskAut × ℂ => autMap q.1 q.2) ∘ fun p : S05.D × S05.D => (P88.autI (G p.2), z)) p)) :=
  P88.measurable_autMap2.comp (mvF z)
lemma measurable_mv (z : ℂ) : Measurable fun p => mv p z := mvG z

lemma aut_closed (g : DiskAut) : MapsTo (autMap g) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun _ hz =>
  mem_closedBall_zero_iff.2 (P88.autMap_le g (mem_closedBall_zero_iff.1 hz))

lemma mv_onto (p : S05.D × S05.D) : ConfOnto (mv p) dWin dWin := by
  obtain ⟨a1, a2, a3, a4⟩ := aut_onto (G p.1)
  obtain ⟨b1, b2, b3, b4⟩ := aut_onto (P88.autI (G p.2))
  refine ⟨a1.comp b1 b2, a2.comp b2, a3.comp b3 b2, a4.comp b4⟩

lemma mv_cont (p : S05.D × S05.D) : ContinuousOn (mv p) (Metric.closedBall 0 1) :=
  (cont_aut _).comp (cont_aut _) (aut_closed _)

lemma mv_closed (p : S05.D × S05.D) : MapsTo (mv p) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
  (aut_closed _).comp (aut_closed _)

lemma aut_circle (g : DiskAut) : autMap g '' boundaryCircle = boundaryCircle := by
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact P88.autMap_circle g hz) fun z hz => ?_
  exact ⟨autMap (P88.autI g) z, P88.autMap_circle _ hz, P88.autMap_autI g (le_of_eq hz)⟩

lemma mv_circle (p : S05.D × S05.D) : mv p '' boundaryCircle = boundaryCircle := by
  rw [show mv p = autMap (G p.1) ∘ autMap (P88.autI (G p.2)) from rfl, image_comp, aut_circle, aut_circle]

/-- **Disks of the same class.** -/
theorem mv_field {γ : ℝ} {d y : S05.D} (hd : Ok d) (hy : Ok y) (h : root γ d = root γ y) :
    S05.unitField γ y.1 = chg γ dWin (mv (d, y)) (S05.unitField γ d.1) := by
  classical
  have r1 : root γ d = rep γ d := ite_eq_left hd
  have r2 : root γ y = rep γ y := ite_eq_left hy
  have e : chg γ dWin (autMap (G d)) (S05.unitField γ d.1) = chg γ dWin (autMap (G y)) (S05.unitField γ y.1) := by
    rw [← rep_field hd, ← rep_field hy, ← r1, ← r2, h]
  have e2 := congrArg (chg γ dWin (autMap (P88.autI (G y)))) e
  rw [chg_comp γ (P88.conf_aut _) (P88.conf_aut _), chg_comp γ (P88.conf_aut _) (P88.conf_aut _)] at e2
  have e3 : chg γ dWin (autMap (G y) ∘ autMap (P88.autI (G y))) (S05.unitField γ y.1) = S05.unitField γ y.1 := by
    have h4 : EqOn (autMap (G y) ∘ autMap (P88.autI (G y))) id (points dWin) := fun z hz =>
      P88.autMap_autI (G y) (P88.mem_disk.1 hz).le
    rw [S03S2.chg_congr' γ h4]
    exact chg_id γ _
  rw [e3] at e2
  exact e2.symm

lemma root_bad {γ : ℝ} {d y : S05.D} (hy : Ok y) (h : root γ d = root γ y) : Ok d := by
  classical
  by_contra hd
  have r1 : root γ d = ((0, 0, 0), 1) := ite_eq_right hd
  have r2 : root γ y = rep γ y := ite_eq_left hy
  have e : (rep γ y).1.2.1 = 0 := by rw [← r2, ← h, r1]
  have e1 : ((y.1.2.1.map (move y) : FiniteMeasure ℂ) : Measure ℂ) = 0 := by
    have : y.1.2.1.map (move y) = 0 := e
    rw [this]; rfl
  rw [FiniteMeasure.toMeasure_map] at e1
  exact hy.1.2.2 ((Measure.map_eq_zero_iff (measurable_move1 y).aemeasurable).1 e1)

end CriticalFK.P157
