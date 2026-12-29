import CriticalFK.P967Plan
import CriticalFK.P1665Entries
import CriticalFK.P1665Borel
import CriticalFK.P966Fine

/-! P1665: the piece `P967.Gap5` (`CutAddresses`). Outside of a small mass every node of a chart, except
the roots of the stopped terminals, repeats a path of the primary tree at finitely many addresses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1665
open S08 I01 P1153 P1311 P1291

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

theorem Nice.sub (H : Nice p ω m) (g : P966.Fine p ω m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Nice (P966.sub p ω φ) () m where
  good := (g.sub hφ).good
  dense := H.dense
  neutral := ⟨H.neutral.1, H.neutral.2⟩
  ends := H.ends
  bit j := H.bit (φ j)

/-- One sample at which the chart is realized at all large sizes. -/
theorem sample_reach (H : Nice p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) : ∃ F : Finset S12.Address, ∀ᶠ j in atTop,
      (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m o i) →
      P967.cutPath c (p.finite j ω) (p.scale j) m o i a ≠ P967.restPath →
      ∃ b ∈ F, P967.cutPath c (p.finite j ω) (p.scale j) m o i a = P967.nodePath
        (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) b) := by
  obtain ⟨F, hF⟩ : ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
      cutEntry c (p.finite j ω) (p.scale j) m o i = some d →
      (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m o i) → Reach F (p.finite j ω) (p.scale j) a d := by
    cases o with
    | none => exact nuisance_reach H hr i a
    | some b => exact block_reach H hr b i a
  refine ⟨F, hF.mono fun j h hs hne => ?_⟩
  unfold P967.cutPath at hne ⊢
  dsimp only [finiteChartCut] at hne ⊢
  cases hd : cutEntry c (p.finite j ω) (p.scale j) m o i with
  | none => rw [hd] at hne; exact absurd rfl hne
  | some d =>
    rw [hd] at hne
    simp only [Option.map_some, Option.getD_some, callerTree] at hne ⊢
    cases he : descendCaller (p.finite j ω).2.1 d a with
    | none => rw [he] at hne; exact absurd rfl hne
    | some d' =>
      obtain ⟨b, hb, d'', h1, h2⟩ := h d hd hs d' he
      refine ⟨b, hb, ?_⟩
      simp only [finitePrimary, h1]
      exact h2

/-- The first `n` addresses. -/
def firsts (n : ℕ) : Finset S12.Address := (Finset.range n).biUnion fun k => (Encodable.decode (α := S12.Address) k).toFinset

theorem firsts_mono : Monotone firsts := fun _ _ h =>
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)

theorem firsts_cover (F : Finset S12.Address) : ∃ n, F ⊆ firsts n := by
  refine ⟨F.sup Encodable.encode + 1, fun b hb => Finset.mem_biUnion.2 ⟨Encodable.encode b, ?_, by simp⟩⟩
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) hb))

theorem Bad.mono {bound o i a F F' j} (h : F ⊆ F') : Bad p c bound o i a F' j ⊆ Bad p c bound o i a F j :=
  fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, fun b hb => hz.1.2.2 b (h hb)⟩, hz.2⟩

/-- **A good sample is exceptional at finitely many sizes only.** -/
theorem sample_good (H : Nice p ω m) (g : P966.Fine p ω m) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ)
    (a : S12.Address) : ∃ N, ∀ j ≥ N, (ω, m) ∉ Bad p c bound o i a (firsts N) j := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ n, ∃ᶠ j in atTop, (ω, m) ∈ Bad p c bound o i a (firsts n) j := fun n => by
    refine frequently_atTop.2 fun M => ?_
    obtain ⟨j, hj, h⟩ := hcon (max n M)
    exact ⟨j, (le_max_right _ _).trans hj, Bad.mono (firsts_mono (le_max_left _ _)) h⟩
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently hfr
  obtain ⟨F, hF⟩ := sample_reach (p := P966.sub p ω φ) (c := c) (H.sub g hφ.tendsto_atTop)
    (Eventually.of_forall fun j => (hbad j).2.2) o i a
  obtain ⟨n, hn⟩ := firsts_cover F
  obtain ⟨j, hj, hge⟩ := (hF.and (eventually_ge_atTop n)).exists
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hbad j
  obtain ⟨b, hb, he⟩ := hj h1 h2
  exact h3 b (firsts_mono hge (hn hb)) he

theorem chart_dominated (p : PrimaryData Ω) [IsProbabilityMeasure p.law] (c : FiniteChartCode) (bound : ℕ) :
    ∃ ν : Measure (Ω × MosaicMarks), IsFiniteMeasure ν ∧ ν ≪ p.law.prod mosaicMarkLaw ∧
      ∀ j, finiteChartMeasure p c bound j ≤ ν := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let R : Set MosaicMarks := univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound
  have hR : mosaicMarkLaw R < ∞ := by
    have hbox := Measure.count_apply_lt_top.mpr
      (P551.rankBox_finite (mosaicRequests c.key.requests).length bound)
    simpa [R, mosaicMarkLaw, Measure.prod_prod] using hbox
  refine ⟨(p.law.prod mosaicMarkLaw).restrict (univ ×ˢ R), ⟨?_⟩, Measure.restrict_le_self.absolutelyContinuous,
    fun j => ?_⟩
  swap
  · refine Measure.restrict_mono (fun z hz => ?_) le_rfl
    exact ⟨mem_univ _, mem_univ _, hz.1.1.1, hz.1.2⟩
  rw [Measure.restrict_apply_univ, Measure.prod_prod, measure_univ, one_mul]
  exact hR

/-- **The piece `Gap5` of the plan of P967.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P967.Gap5 := by
  intro Ω _ p hp c bound o i a η hη
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  obtain ⟨ν, hν, hac, hle⟩ := chart_dominated p c bound
  let T : ℕ → Set (Ω × MosaicMarks) := fun N => ⋃ j ≥ N, Bad p c bound o i a (firsts N) j
  have hT : ∀ N, MeasurableSet (T N) := fun N =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => bad_measurable hp c bound o i a _ j
  have hanti : Antitone T := fun M N h z hz => by
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨j, le_trans h hj, Bad.mono (firsts_mono h) hz⟩
  have hnull : ν (⋂ N, T N) = 0 := by
    refine hac (measure_mono_null (t := {z | ¬ ∃ N, ∀ j ≥ N, z ∉ Bad p c bound o i a (firsts N) j}) ?_ ?_)
    · rintro z hz ⟨N, hN⟩
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hz N)
      exact hN j hj h
    · refine ae_iff.1 ?_
      filter_upwards [P1341.ready_ae h1 h3 hp, ends_ae h1 h3 hp, P966.fine_ae h1 h3 hp] with z k1 k2 k3
      exact sample_good ⟨k1.good, k1.dense, k1.neutral, k2, k1.bit⟩ k3 bound o i a
  have hlim : Tendsto (fun N => ν (T N)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (fun N => (hT N).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  obtain ⟨N, hN⟩ := (hlim.eventually (Iic_mem_nhds hη)).exists
  refine ⟨firsts N, (eventually_ge_atTop N).mono fun j hj => ?_⟩
  have hE := P1115.event_measurable p c bound j (hp.1.2.1 j).2.1
  calc _ = finiteChartMeasure p c bound j (Bad p c bound o i a (firsts N) j) := by
        unfold finiteChartMeasure
        rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE, Bad, inter_assoc, inter_self]
    _ ≤ ν (Bad p c bound o i a (firsts N) j) := hle j _
    _ ≤ ν (T N) := measure_mono (subset_iUnion₂_of_subset j hj subset_rfl)
    _ ≤ η := hN

end CriticalFK.P1665

#print axioms CriticalFK.P1665.Gap5_of
