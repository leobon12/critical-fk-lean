import CriticalFK.P1244Fair
import CriticalFK.P1244Local
import CriticalFK.P1244Window

/-! P1244: passage of the disk identity to the sphere law, first for the cut
collections, then for bounded continuous functions of all loops. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1244
open S10 P38 P203 P1084 P1166

variable {p : Bool} {Q : Measure WallSample}

/-- Dominated convergence of an identity between an integral over `T` and a multiple. -/
theorem identity_limit {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : ℕ → X → ℂ} {f : X → ℂ} {T : Set X} (hT : MeasurableSet T) (hF : ∀ n, Measurable (F n))
    (h1 : ∀ n x, ‖F n x‖ ≤ 1) (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (c : ℝ)
    (h : ∀ᶠ n in atTop, ∫ x, (if x ∈ T then F n x else 0) ∂μ = c • ∫ x, F n x ∂μ) :
    ∫ x, (if x ∈ T then f x else 0) ∂μ = c • ∫ x, f x ∂μ := by
  have t1 : Tendsto (fun n => ∫ x, (if x ∈ T then F n x else 0) ∂μ) atTop
      (𝓝 (∫ x, (if x ∈ T then f x else 0) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((hF n).ite hT measurable_const).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) (hl.mono fun x hx => ?_)
    · split_ifs
      · exact h1 n x
      · simp
    · split_ifs
      · exact hx
      · exact tendsto_const_nhds
  have t2 : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hF n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (h1 n)) hl
  exact tendsto_nhds_unique t1 ((t2.const_smul c).congr' (h.mono fun n hn => hn.symm))

/-- The finite disk identity on one window. -/
theorem disk_window (hF : S43.U6_1a) (hd : DiskSignFactorization) (R : ℕ) {C : Set ST3.Loop}
    (hC : MeasurableSet C) {g : ST3.LoopCollection × ST3.Loop → ℂ} (hg : Measurable g)
    (e k : Bool) :
    ∫ x in Prod.snd ⁻¹' labWindow p C,
        (if x.2 ∈ labelSet p e k then g (unmarked x.1.2, x.2.loop) else 0) ∂diskCampbell p R =
      (1 / 4 : ℝ≥0∞).toReal • ∫ x in Prod.snd ⁻¹' labWindow p C,
        g (unmarked x.1.2, x.2.loop) ∂diskCampbell p R := by
  rw [window_integral_label (disk_ae_labelled hF p R) hC hg (measurableSet_labelSet p e k),
    window_integral (disk_ae_labelled hF p R) hC hg, disk_uniform hF hd p R e k,
    Measure.restrict_smul, integral_smul_measure]

section Limit
variable {C : Set ST3.Loop} {g : ST3.LoopCollection × ST3.Loop → ℂ}

/-- A function of the cut collection and of the loop. -/
def cutFun (n : ℕ) (g : ST3.LoopCollection × ST3.Loop → ℂ)
    (y : ST3.LoopCollection × ST3.Loop) : ℂ := g (cutLoops n y.1, y.2)

theorem measurable_cutFun (n : ℕ) (hg : Measurable g) : Measurable (cutFun n g) :=
  hg.comp (((measurable_cutLoops n).comp measurable_fst).prodMk measurable_snd)

/-- The same function, cut to a set of walls. -/
def cutObs (n : ℕ) (g : ST3.LoopCollection × ST3.Loop → ℂ) (T : Set S10.Wall)
    (x : ST3.LoopCollection × S10.Wall) : ℂ := if x.2 ∈ T then cutFun n g (x.1, x.2.loop) else 0

theorem measurable_cutObs (n : ℕ) (hg : Measurable g) {T : Set S10.Wall} (hT : MeasurableSet T) :
    Measurable (cutObs n g T) := by
  have h : Measurable fun x : ST3.LoopCollection × S10.Wall => (x.1, x.2.loop) :=
    measurable_fst.prodMk (P206.measurable_wallCode.fst.comp measurable_snd)
  exact Measurable.ite (measurable_snd hT) ((measurable_cutFun n hg).comp h) measurable_const

theorem norm_cutObs (n : ℕ) (h1 : ∀ y, ‖g y‖ ≤ 1) (T : Set S10.Wall)
    (x : ST3.LoopCollection × S10.Wall) : ‖cutObs n g T x‖ ≤ 1 := by
  unfold cutObs
  split_ifs
  · exact h1 _
  · simp

theorem local_cutObs (n : ℕ) (g : ST3.LoopCollection × ST3.Loop → ℂ) (T : Set S10.Wall) :
    LocalObservable n (cutObs n g T) :=
  localObservable_cut n fun x => if x.2 ∈ T then g (x.1, x.2.loop) else 0

theorem cutObs_univ (n : ℕ) (g : ST3.LoopCollection × ST3.Loop → ℂ)
    (x : ST3.LoopCollection × S10.Wall) : cutObs n g univ x = cutFun n g (x.1, x.2.loop) :=
  ite_eq_left (mem_univ _)

/-- The identity for the cut collections under the sphere law. -/
theorem sphere_cut (hF : S43.U6_1a) (hd : DiskSignFactorization) (hp : DiskPassage p Q)
    (hC : MeasurableSet C) (hW : DiskWindow p (labWindow p C)) (hg : Measurable g)
    (h1 : ∀ y, ‖g y‖ ≤ 1) (e k : Bool) {n : ℕ}
    (hn : ∀ W ∈ labWindow p C, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) :
    ∫ x in Prod.snd ⁻¹' labWindow p C, (if x.2 ∈ labelSet p e k then
        cutFun n g (unmarked x.1.2, x.2.loop) else 0) ∂wallCampbell Q =
      (1 / 4 : ℝ≥0∞).toReal • ∫ x in Prod.snd ⁻¹' labWindow p C,
        cutFun n g (unmarked x.1.2, x.2.loop) ∂wallCampbell Q := by
  have t1 := hp _ hW n hn _ (measurable_cutObs n hg (measurableSet_labelSet p e k))
    (norm_cutObs n h1 _) (local_cutObs n g _)
  have t2 := hp _ hW n hn _ (measurable_cutObs n hg MeasurableSet.univ)
    (norm_cutObs n h1 _) (local_cutObs n g _)
  simp only [cutObs_univ] at t2
  refine tendsto_nhds_unique t1 ((t2.const_smul (1 / 4 : ℝ≥0∞).toReal).congr fun R => ?_)
  exact (disk_window hF hd R hC (measurable_cutFun n hg) e k).symm

theorem cutFun_tendsto (hs : SphereGeometry p Q) (hE : Enclosed Q) (hc : Continuous g) :
    ∀ᵐ x ∂wallCampbell Q, Tendsto (fun n => cutFun n g (unmarked x.1.2, x.2.loop)) atTop
      (𝓝 (g (unmarked x.1.2, x.2.loop))) := by
  have hcut : ∀ᵐ x ∂wallCampbell Q,
      Tendsto (fun n => cutLoops n (unmarked x.1.2)) atTop (𝓝 (unmarked x.1.2)) :=
    (P208.ae_wallCampbell_iff _ _).2 ((ae_cut_tendsto hs hE).mono fun _ hx _ _ => hx)
  filter_upwards [hcut] with x hx
  exact (hc.tendsto (unmarked x.1.2, x.2.loop)).comp (hx.prodMk_nhds tendsto_const_nhds)

/-- The identity for bounded continuous functions of all loops. -/
theorem sphere_window (hF : S43.U6_1a) (hd : DiskSignFactorization) (hs : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) (hp : DiskPassage p Q) (hE : Enclosed Q)
    (hC : MeasurableSet C) (hW : DiskWindow p (labWindow p C)) (hg : Measurable g)
    (hc : Continuous g) (h1 : ∀ y, ‖g y‖ ≤ 1) (e k : Bool) :
    ∫ x in Prod.snd ⁻¹' labWindow p C, (if x.2 ∈ labelSet p e k then
        g (unmarked x.1.2, x.2.loop) else 0) ∂wallCampbell Q =
      (1 / 4 : ℝ≥0∞).toReal • ∫ x in Prod.snd ⁻¹' labWindow p C,
        g (unmarked x.1.2, x.2.loop) ∂wallCampbell Q := by
  have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' labWindow p C)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact sphereWindow_finite hF hs hl hW⟩
  obtain ⟨N, hN⟩ := hW.bounded
  have hm (n : ℕ) : Measurable fun x : PalmSample => cutFun n g (unmarked x.1.2, x.2.loop) :=
    (measurable_cutFun n hg).comp measurable_unsign
  refine identity_limit _ (T := {x : PalmSample | x.2 ∈ labelSet p e k})
    (measurable_snd (measurableSet_labelSet p e k)) hm (fun n x => h1 _)
    (ae_restrict_of_ae (cutFun_tendsto hs hE hc)) _ ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact sphere_cut hF hd hp hC hW hg h1 e k fun W hWl =>
    (hN W hWl).trans (P1166.disk_mono hn)

end Limit

end CriticalFK.P1244
