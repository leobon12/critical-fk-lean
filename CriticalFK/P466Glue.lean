import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-! P466: two paths which agree up to every time before `σ`, after changes of time, agree up to `σ`. Deterministic; the second path has
the property `H` that its pasts determine the time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P466

/-- `φ` changes the time of `β` on `[0,s]` to the time of `β'`. -/
def Runs (β β' : ℝ≥0 → ℂ) (φ : ℝ≥0 → ℝ≥0) (s : ℝ≥0) : Prop :=
  ContinuousOn φ (Icc 0 s) ∧ StrictMonoOn φ (Icc 0 s) ∧ φ 0 = 0 ∧ ∀ r ≤ s, β' (φ r) = β r

variable {β β' : ℝ≥0 → ℂ} {φ ψ : ℝ≥0 → ℝ≥0} {s s' r σ : ℝ≥0}

theorem Runs.mono (h : Runs β β' φ s) (hs : s' ≤ s) : Runs β β' φ s' :=
  ⟨h.1.mono (Icc_subset_Icc_right hs), h.2.1.mono (Icc_subset_Icc_right hs), h.2.2.1, fun r hr => h.2.2.2 r (hr.trans hs)⟩

theorem Runs.image_time (h : Runs β β' φ s) : φ '' Icc 0 s = Icc 0 (φ s) := by
  apply Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨zero_le, h.2.1.monotoneOn hr ⟨zero_le, le_rfl⟩ hr.2⟩
  · have := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) h.1
    rwa [h.2.2.1] at this

theorem Runs.image (h : Runs β β' φ s) : β' '' Icc 0 (φ s) = β '' Icc 0 s := by
  rw [← h.image_time, image_image]
  exact image_congr fun r hr => h.2.2.2 r hr.2

/-- The pasts of `β'` determine the time. -/
def Pasts (β' : ℝ≥0 → ℂ) : Prop := ∀ a b, β' '' Icc 0 a = β' '' Icc 0 b → a = b

theorem Runs.unique (H : Pasts β') (h : Runs β β' φ s) (h' : Runs β β' ψ s') (hr : r ≤ s) (hr' : r ≤ s') : φ r = ψ r :=
  H _ _ ((h.mono hr).image.trans (h'.mono hr').image.symm)

/-- **Gluing.** `L` is the limit of `β` at `σ` (`σ` finite); the second path does not go to `∞` with this limit. -/
theorem runs_glue (H : Pasts β') (hβ : Continuous β) (hβ' : Continuous β') (hσ : 0 < σ)
    (h : ∀ s < σ, ∃ φ, Runs β β' φ s) (hfar : ¬ ∃ u : ℕ → ℝ≥0, Tendsto u atTop atTop ∧ Tendsto (fun n => β' (u n)) atTop (𝓝 (β σ))) :
    ∃ φ, Runs β β' φ σ := by
  choose! Φ hΦ using h
  let θ : ℝ≥0 → ℝ≥0 := fun r => Φ r r
  have hθ : ∀ s < σ, ∀ r ≤ s, θ r = Φ s r := fun s hs r hr =>
    show Φ r r = Φ s r from Runs.unique H (hΦ r (hr.trans_lt hs)) (hΦ s hs) le_rfl hr
  have hm : StrictMonoOn θ (Ico 0 σ) := fun a ha b hb hab => by
    rw [hθ b hb.2 a hab.le]; exact (hΦ b hb.2).2.1 ⟨zero_le, hab.le⟩ ⟨zero_le, le_rfl⟩ hab
  have hv : ∀ r < σ, β' (θ r) = β r := fun r hr => (hΦ r hr).2.2.2 r le_rfl
  have h0 : θ 0 = 0 := (hΦ 0 hσ).2.2.1
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto' (α := ℝ≥0) hσ
  have hlim : Tendsto (fun n => β (u n)) atTop (𝓝 (β σ)) := (hβ.tendsto σ).comp hu3
  have hmu : Monotone fun n => θ (u n) := fun m n hmn =>
    hm.monotoneOn ⟨zero_le, (hu2 m).2⟩ ⟨zero_le, (hu2 n).2⟩ (hu1.monotone hmn)
  have hb : BddAbove (θ '' Ico 0 σ) := by
    by_contra hb
    refine hfar ⟨fun n => θ (u n), tendsto_atTop_atTop_of_monotone hmu fun b => ?_, ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := not_bddAbove_iff.1 hb b
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hu3).1 r hr.2).exists
      exact ⟨n, h1.le.trans (hm.monotoneOn hr ⟨zero_le, (hu2 n).2⟩ hn.le)⟩
    · exact hlim.congr fun n => (hv _ (hu2 n).2).symm
  set t := sSup (θ '' Ico 0 σ) with ht
  have hle : ∀ r < σ, θ r < t := fun r hr => by
    obtain ⟨q, hq, hq1⟩ := exists_between hr
    exact (hm ⟨zero_le, hr⟩ ⟨zero_le, hq1⟩ hq).trans_le (le_csSup hb ⟨q, ⟨zero_le, hq1⟩, rfl⟩)
  let φ : ℝ≥0 → ℝ≥0 := fun r => if r < σ then θ r else t
  have e1 : ∀ r < σ, φ r = θ r := fun r hr => ite_eq_left hr
  have e2 : φ σ = t := ite_eq_right (lt_irrefl _)
  have hmo : StrictMonoOn φ (Icc 0 σ) := fun a ha b hb' hab => by
    have ha' : a < σ := hab.trans_le hb'.2
    rw [e1 a ha']
    rcases hb'.2.lt_or_eq with h | rfl
    · rw [e1 b h]; exact hm ⟨zero_le, ha'⟩ ⟨zero_le, h⟩ hab
    · rw [e2]; exact hle a ha'
  have hts : Tendsto θ (𝓝[<] σ) (𝓝 t) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (Nonempty.image θ (⟨0, le_rfl, hσ⟩ : (Ico 0 σ).Nonempty)) ha
      filter_upwards [Ioo_mem_nhdsLT hr.2] with q hq
      exact h1.trans (hm hr ⟨zero_le, hq.2⟩ hq.1)
    · filter_upwards [self_mem_nhdsWithin] with q hq using (hle q hq).trans ha
  have hc : ContinuousOn φ (Icc 0 σ) := by
    intro r hr
    rcases hr.2.lt_or_eq with h | rfl
    · obtain ⟨q, hq, hq1⟩ := exists_between h
      have h1 := (hΦ q hq1).1 r ⟨zero_le, hq.le⟩
      have h2 : ContinuousWithinAt φ (Icc 0 q) r := h1.congr (fun a ha => by rw [e1 a (ha.2.trans_lt hq1), hθ q hq1 a ha.2])
        (by rw [e1 r h, hθ q hq1 r hq.le])
      refine h2.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Iio_mem_nhds hq) fun a ha => ⟨zero_le, le_of_lt ha⟩)
    · have h1 : Tendsto φ (𝓝[<] r) (𝓝 t) := hts.congr' (by
        filter_upwards [self_mem_nhdsWithin] with q hq using (e1 q hq).symm)
      have h2 : ContinuousWithinAt φ (Iio r) r := by unfold ContinuousWithinAt; rw [e2]; exact h1
      refine (continuousWithinAt_insert_self.2 h2).mono fun a ha => ?_
      rcases ha.2.lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl h
  refine ⟨φ, hc, hmo, by rw [e1 0 hσ, h0], fun r hr => ?_⟩
  rcases hr.lt_or_eq with h | rfl
  · rw [e1 r h, hv r h]
  · rw [e2]
    have h1 : Tendsto (fun n => θ (u n)) atTop (𝓝 t) := by
      refine hts.comp (tendsto_nhdsWithin_iff.2 ⟨hu3, Eventually.of_forall fun n => (hu2 n).2⟩)
    exact tendsto_nhds_unique ((hβ'.tendsto t).comp h1) (hlim.congr fun n => (hv _ (hu2 n).2).symm)

end CriticalFK.P466
