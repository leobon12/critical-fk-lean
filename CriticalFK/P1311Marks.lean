import CriticalFK.P1311Times
import CriticalFK.P662Events
import CriticalFK.P872Plan
import CriticalFK.P657Root

/-! P1311: at almost every sample and almost every choice of the marks the side lengths converge at
all neutral times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-- All times but countably many are continuity times. -/
theorem jumps_countable (w : S12.SidePath) : {t | ¬ ContinuousAt (fun t => w t) t}.Countable := by
  have hc : ∀ s, IsCadlag (cd w s) := fun s => by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
    refine ⟨fun t => (h0.continuousAt.comp_continuousWithinAt (w.cadlag.1 t)), fun t => ?_⟩
    obtain ⟨l, hl⟩ := w.cadlag.2 t
    exact ⟨l s, (h0.tendsto l).comp hl⟩
  refine ((countable_iUnion fun s => MoT.S32L4.countable_jumps (hc s))).mono fun t ht => ?_
  by_contra h
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at h
  refine ht (continuousAt_iff_continuous_left'_right'.mpr ⟨?_, w.cadlag.1 t⟩)
  have h1 : ∀ s, Tendsto (fun t => w t s) (𝓝[<] t) (𝓝 (w t s)) := fun s => by
    have := cd_left w s t
    rwa [h s] at this
  have h2 := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto (fun s => w t s)
  exact h2.comp (tendsto_pi_nhds.mpr h1)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- A side length after `i` steps is a value of the path. -/
theorem side_eval {P : ℝ} (hP : 1 < P) (x : PalmSample) (a : S12.Address) (s : Fin 2) (i : ℕ) (t : ℝ≥0)
    (ht : ⌊F05.peelingTime P * t⌋₊ = i) :
    (sd (fs x a i) s : ℝ) / P =
      Sum.elim (fun _ => 0) (fun v => cd (path v) s t) (finitePrimary x P (pairAreaUnit P) a) := by
  unfold finitePrimary
  cases hc : finiteCaller x a with
  | none => simp [fs, hc, sd]
  | some c =>
    simp only [Sum.elim_inr]
    change _ = cd (callerPath x.2.1 c P) s t
    rw [P661.callerPath_eq, sides_cd hP, mesh_floor hP, ht, fs_some hc]

theorem cd_measurable (s : Fin 2) (t : ℝ≥0) : Measurable fun w : S12.SidePath => cd w s t := by
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
  exact h0.measurable.comp (GMCTilings.CadlagPath.measurable_eval t)

theorem time_measurable (lo hi : ℚ) (k : ℕ) : Measurable fun m : MosaicMarks => mosaicTime m (.mark lo hi k) := by
  unfold mosaicTime
  exact measurable_const.add (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))

/-- One coordinate at one time, read from an entry of the primary table. -/
def entry (s : Fin 2) (t : ℝ≥0) : Unit ⊕ S12.PrimaryNode → ℝ := Sum.elim (fun _ => 0) (fun v => cd (path v) s t)

theorem entry_measurable (s : Fin 2) (t : ℝ≥0) : Measurable (entry s t) := by
  have h : Measurable fun v : S12.PrimaryNode => path v := by fun_prop
  exact measurable_const.sumElim ((cd_measurable s t).comp h)

theorem step_measurable (hp : IsPrimaryExtraction p) {j : ℕ} (hP : 1 < p.scale j) (a : S12.Address) (s : Fin 2)
    (i : ℕ) : Measurable fun ω : Ω => (sd (fs (p.finite j ω) a i) s : ℝ) / p.scale j := by
  have hT := P163.clock_pos hP
  have h2 : ⌊F05.peelingTime (p.scale j) * ((i / F05.peelingTime (p.scale j)).toNNReal : ℝ≥0)⌋₊ = i := by
    rw [Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ hT.ne', Nat.floor_natCast]
  have h3 : Measurable fun ω => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a :=
    (measurable_pi_apply a).comp (hp.2.2.2.2.2.1.1.1 j)
  have h4 := funext fun ω => side_eval hP (p.finite j ω) a s i _ h2
  rw [h4]
  exact (entry_measurable s _).comp h3

theorem count_measurable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {g : ℕ → X → ℝ} (hg : ∀ i, Measurable (g i))
    {n : Y → ℕ} (hn : Measurable n) : Measurable fun z : X × Y => g (n z.2) z.1 := by
  have h4 : Measurable fun y : X × ℕ => g y.2 y.1 := measurable_from_prod_countable_left hg
  exact h4.comp (measurable_fst.prodMk (hn.comp measurable_snd))

theorem floor_measurable (T : ℝ) (lo hi : ℚ) (k : ℕ) :
    Measurable fun m : MosaicMarks => ⌊T * mosaicTime m (.mark lo hi k)⌋₊ :=
  Nat.measurable_floor.comp (measurable_const.mul (time_measurable lo hi k))

theorem mark_measurable (hp : IsPrimaryExtraction p) {j : ℕ} (hP : 1 < p.scale j) (a : S12.Address) (s : Fin 2)
    (lo hi : ℚ) (k : ℕ) : Measurable (fun z => markValue p a s lo hi k j z) := by
  have h1 := step_measurable hp hP a s
  have h2 := floor_measurable (F05.peelingTime (p.scale j)) lo hi k
  have h3 := count_measurable h1 h2
  exact h3

/-- **Neutral times.** -/
theorem mark_limits (hp : IsPrimaryExtraction p) [SFinite p.law]
    (hn : ∀ᵐ ω ∂p.law, ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, MarkLimits p z := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  -- one node, one side, one time
  suffices H : ∀ (a : S12.Address) (s : Fin 2) (lo hi : ℚ) (k : ℕ), 0 ≤ lo → lo < hi →
      ∀ᵐ z ∂p.law.prod mosaicMarkLaw, (∃ v, (p.limit z.1).tree a = .inr v) →
        ∃ w, Tendsto (fun j => markValue p a s lo hi k j z) atTop (𝓝 w) by
    have H' := ae_all_iff.mpr fun a => ae_all_iff.mpr fun s => ae_all_iff.mpr fun lo =>
      ae_all_iff.mpr fun hi => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h1 => ae_all_iff.mpr (H a s lo hi k h1)
    filter_upwards [H'] with z hz a hv s lo hi k h1 h2
    exact hz a s lo hi k h1 h2 hv
  intro a s lo hi k h1 h2
  suffices H : ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
      ∃ w, Tendsto (fun j => if 1 < p.scale j then markValue p a s lo hi k j z else 0) atTop (𝓝 w) by
    filter_upwards [H] with z ⟨w, hw⟩ _
    refine ⟨w, hw.congr' ?_⟩
    filter_upwards [hp.1.eventually_gt_atTop 1] with j hj
    simp [hj]
  refine P662.ae_prod_of_ae_ae (MeasurableSet.nullMeasurableSet ?_) ?_
  · refine measurableSet_exists_tendsto fun j => ?_
    by_cases hj : 1 < p.scale j
    · simpa [hj] using mark_measurable hp hj a s lo hi k
    · simp [hj]
  filter_upwards [hn] with ω hω
  have h1' : (0:ℝ) ≤ lo := by exact_mod_cast h1
  have h2' : (lo:ℝ) < hi := by exact_mod_cast h2
  -- the time avoids a countable set
  have avoid : ∀ S : Set ℝ, S.Countable → ∀ᵐ m ∂mosaicMarkLaw, 0 < m.1 (4, [], k) ∧
      mosaicTime m (.mark lo hi k) ∉ S := by
    intro S hS
    have e1 : ∀ᵐ u ∂seedLaw, lo + ((hi:ℝ) - lo) * u ∉ S := by
      refine ae_restrict_of_ae ?_
      have : ((fun u : ℝ => lo + ((hi:ℝ) - lo) * u) ⁻¹' S).Countable :=
        hS.preimage fun x y h => by
          have h3 : (hi:ℝ) - lo ≠ 0 := by linarith
          simpa [h3] using h
      exact this.ae_notMem volume
    have e2 : ∀ᵐ u ∂seedsLaw, lo + ((hi:ℝ) - lo) * u (4, [], k) ∉ S := by
      have : IsProbabilityMeasure seedLaw := P657.seed_probability
      exact (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)).quasiMeasurePreserving.ae e1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae e2,
      Measure.quasiMeasurePreserving_fst.ae P872.interior_ae] with m h3 h4
    exact ⟨(h4 k).1, h3⟩
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · filter_upwards with m
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(P872.present_ae (hω a)).1 ht] with j hj
    simp [markValue, fs, hj, sd]
  · filter_upwards [avoid ((fun t : ℝ≥0 => (t:ℝ)) '' {t | ¬ ContinuousAt (fun t => path v t) t})
      ((jumps_countable (path v)).image _)] with m ⟨h3, h4⟩
    have h5 : 0 ≤ mosaicTime m (.mark lo hi k) := by
      simp only [mosaicTime]; nlinarith
    set t : ℝ≥0 := ⟨_, h5⟩ with htd
    have hct : ContinuousAt (fun t => path v t) t := by
      by_contra h
      exact h4 ⟨t, h, rfl⟩
    obtain ⟨q1, q2⟩ := P873.node_limit ht (hω a)
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
    refine ⟨path v t s, ((h0.tendsto _).comp (P661.tendsto_eval ((hc1.tendsto _).comp q1) hct)).congr' ?_⟩
    filter_upwards [q2, hp.1.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    have h6 := side_eval hP (p.finite j ω) a s _ t rfl
    simp only [ite_eq_left hP, Function.comp, finitePrimary, hc, Sum.elim_inr, id] at h6 ⊢
    exact h6.symm

end CriticalFK.P1311
