import CriticalFK.P1193One
import CriticalFK.P1193Kernel
import CriticalFK.P1193Regular

/-! P1193: the limit laws of one entry as a kernel, which is weakly continuous at regular data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open I01 P564

def lawOf (x : Entry) : Measure S12.PrimaryInput :=
  Sum.elim (fun _ => Measure.dirac S12.emptyPrimary)
    (fun r => if h : ∃ ν, IsLaw r x.2.1 x.2.2 ν then h.choose else Measure.dirac S12.emptyPrimary) x.1

theorem lawOf_absent {x : Entry} (h : x.1 = .inl ()) : lawOf x = Measure.dirac S12.emptyPrimary := by
  unfold lawOf; rw [h]; rfl

theorem reg_of {x : Entry} (hx : x ∈ regular) {r : ℝ} (hr : x.1 = .inr r) : 0 < r ∧ Reg x.2.1 x.2.2 := by
  rcases hx with h | ⟨⟨s, hs, h⟩, h2⟩
  · rw [hr] at h; cases h
  · rw [hr] at h
    exact ⟨by rw [Sum.inr.inj h]; exact hs, .inr ⟨⟨1, one_pos, rfl⟩, h2⟩⟩

theorem lawOf_present (h : ∀ d, Claim d) {x : Entry} (hx : x ∈ regular) {r : ℝ} (hr : x.1 = .inr r) :
    IsLaw r x.2.1 x.2.2 (lawOf x) := by
  have h1 := one_law h (reg_of hx hr).2 (reg_of hx hr).1
  have e : lawOf x = h1.choose := by
    unfold lawOf; rw [hr]; exact dif_pos h1
  rw [e]
  exact h1.choose_spec

theorem lawOf_probability (h : ∀ d, Claim d) {x : Entry} (hx : x ∈ regular) : IsProbabilityMeasure (lawOf x) := by
  cases hs : x.1 with
  | inl u => rw [lawOf_absent hs]; infer_instance
  | inr r => exact (lawOf_present h hx hs).prob

/-- A limit law is close to a finite law with the same mode. -/
theorem IsLaw.approx {r : ℝ} {m : EntryMode} {e : EntryExtra} {ν : Measure S12.PrimaryInput} (hν : IsLaw r m e ν)
    (hm : Reg m e) (hr : 0 < r) (g : S12.PrimaryInput →ᵇ ℝ) (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℝ) (n : ℕ), N < P ∧ |(n : ℝ) / P - r| < ε ∧ |∫ t, g t ∂entryLaw P n m - ∫ t, g t ∂ν| < ε := by
  have hn : Near (fun j => (j : ℝ) + 1) (fun j => ⌈r * ((j : ℝ) + 1)⌉₊) (fun _ => m) r m e :=
    ⟨(sizes hr).1, (sizes hr).2, tendsto_const_nhds, fun hb => by rw [extra_eq hm hb]; exact tendsto_const_nhds⟩
  have h1 := (sizes hr).1.eventually (eventually_gt_atTop N)
  have h2 := (Metric.tendsto_nhds.1 (sizes hr).2) ε hε
  have h3 := (Metric.tendsto_nhds.1 (hν.lim _ _ _ hn g)) ε hε
  obtain ⟨j, a, b, c⟩ := (h1.and (h2.and h3)).exists
  exact ⟨_, _, a, b, c⟩

theorem lawOf_continuous (h : ∀ d, Claim d) (g : S12.PrimaryInput →ᵇ ℝ) :
    ContinuousOn (fun x => ∫ t, g t ∂lawOf x) regular := by
  obtain ⟨_, _, _⟩ := good_entry
  let _ := pseudoMetrizableSpacePseudoMetric Entry
  intro x hx
  refine tendsto_of_seq_tendsto fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := tendsto_nhdsWithin_iff.1 hy
  have hs : Tendsto (fun j => (y j).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hy1
  cases hx1 : x.1 with
  | inl u =>
    have h1 : ∀ᶠ j in atTop, (y j).1 = .inl () := by
      have := hs.eventually (isOpen_range_inl.mem_nhds (by rw [hx1]; exact mem_range_self u))
      filter_upwards [this] with j hj
      obtain ⟨v, hv⟩ := hj
      exact hv.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with j hj
    change ∫ t, g t ∂lawOf x = ∫ t, g t ∂lawOf (y j)
    rw [lawOf_absent hj, lawOf_absent hx1]
  | inr r =>
    have hL := lawOf_present h hx hx1
    have ex : ∀ j, ∃ (P : ℝ) (n : ℕ), y j ∈ regular → ∀ s, (y j).1 = .inr s → (j : ℝ) < P ∧
        |(n : ℝ) / P - s| < 1 / ((j : ℝ) + 1) ∧
        |∫ t, g t ∂entryLaw P n (y j).2.1 - ∫ t, g t ∂lawOf (y j)| < 1 / ((j : ℝ) + 1) := by
      intro j
      by_cases hj : y j ∈ regular
      · cases hs : (y j).1 with
        | inl u => exact ⟨0, 0, fun _ s hs => by cases hs⟩
        | inr s =>
          obtain ⟨P, n, a⟩ := (lawOf_present h hj hs).approx (reg_of hj hs).2 (reg_of hj hs).1 g j
            (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
          refine ⟨P, n, fun _ s' hs' => ?_⟩
          rw [← Sum.inr.inj hs']
          exact a
      · exact ⟨0, 0, fun hc => absurd hc hj⟩
    choose P n hPn using ex
    have h1 : ∀ᶠ j in atTop, (y j).1 = .inr (val (y j).1) := by
      have := hs.eventually (isOpen_range_inr.mem_nhds (by rw [hx1]; exact mem_range_self r))
      filter_upwards [this] with j hj
      obtain ⟨v, hv⟩ := hj
      rw [← hv]; rfl
    have h2 : Tendsto (fun j => val (y j).1) atTop (𝓝 r) := by
      have := (val_continuous.tendsto x.1).comp hs
      rw [hx1] at this
      exact this
    have lim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have good : ∀ᶠ j : ℕ in atTop, (j : ℝ) < P j ∧ |(n j : ℝ) / P j - val (y j).1| < 1 / ((j : ℝ) + 1) ∧
        |∫ t, g t ∂entryLaw (P j) (n j) (y j).2.1 - ∫ t, g t ∂lawOf (y j)| < 1 / ((j : ℝ) + 1) := by
      filter_upwards [h1, hy2] with j a b using hPn j b _ a
    have near : Near P n (fun j => (y j).2.1) r x.2.1 x.2.2 := by
      refine ⟨tendsto_atTop_mono' _ (good.mono fun j hj => hj.1.le) tendsto_natCast_atTop_atTop, ?_,
        ((continuous_fst.comp continuous_snd).tendsto x).comp hy1, fun hb => ?_⟩
      · have a := squeeze_zero_norm' (f := fun j => (n j : ℝ) / P j - val (y j).1) (good.mono fun j hj => hj.2.1.le) lim0
        have b := a.add h2
        rw [zero_add] at b
        exact b.congr fun j => sub_add_cancel _ _
      · have a : Tendsto (fun j => (y j).2.2) atTop (𝓝 x.2.2) :=
          ((continuous_snd.comp continuous_snd).tendsto x).comp hy1
        refine a.congr' ?_
        have b : ∀ᶠ j in atTop, (y j).2.1.1 = false :=
          (((continuous_fst.comp (continuous_fst.comp continuous_snd)).tendsto x).comp hy1).eventually
            ((isOpen_discrete {false}).mem_nhds hb)
        filter_upwards [b, h1, hy2] with j b1 b2 b3
        exact (extra_eq (reg_of b3 b2).2 b1).symm
    have a := squeeze_zero_norm' (f := fun j => ∫ t, g t ∂entryLaw (P j) (n j) (y j).2.1 - ∫ t, g t ∂lawOf (y j))
      (good.mono fun j hj => hj.2.2.le) lim0
    have b := (hL.lim _ _ _ near g).sub a
    rw [sub_zero] at b
    exact b.congr fun j => sub_sub_cancel _ _

/-- The limit laws as a kernel on all entry data. -/
theorem entry_kernel (h : ∀ d, Claim d) : ∃ K : Kernel Entry S12.PrimaryInput, IsMarkovKernel K ∧
    (∀ x ∈ regular, K x = lawOf x) ∧
    ∀ g : S12.PrimaryInput →ᵇ ℝ, ∀ x ∈ regular, ContinuousAt (fun x => ∫ t, g t ∂K x) x :=
  extend_laws good_entry good_input regular_gdelta ⟨(.inl (), freshMode, entryExtra freshMode), .inl rfl⟩ lawOf
    (fun _ hx => lawOf_probability h hx) (lawOf_continuous h)

end CriticalFK.P1193
