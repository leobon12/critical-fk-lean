import CriticalFK.P1295Plan
import CriticalFK.P1665
import CriticalFK.P967Disks

/-! P1562: every PRESENT node below the root of an entry of a block repeats, up to a small mass, the path of the
primary tree at one of finitely many addresses. `P967.CutAddresses` leaves out the nodes with the path
`restPath`; a present node can have this path too (the two sides are empty, the disk is not a point), and here
such nodes are needed. The proof is the one of `P1665.Gap5_of`, from `P1665.block_reach`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1562
open I01 P559 P1295

/-- The node a of continuation i is present and has none of the paths of the primary tree on E. -/
def missSet (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (E : Finset S12.Address) :
    Set (BlockJoint c) :=
  {x | continuation c b i x a ≠ .inl () ∧ ∀ e ∈ E, P967.nodePath (continuation c b i x a) ≠ P967.nodePath (x.1 e)}

theorem missSet_anti {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {a : S12.Address} {E E' : Finset S12.Address}
    (h : E ⊆ E') : missSet c b i a E' ⊆ missSet c b i a E := fun _ hx => ⟨hx.1, fun e he => hx.2 e (h he)⟩

theorem present_open : IsOpen {v : Unit ⊕ S12.PrimaryNode | v ≠ .inl ()} := by
  have h : {v : Unit ⊕ S12.PrimaryNode | v ≠ .inl ()} = range Sum.inr := by
    ext v; cases v <;> simp
  rw [h]; exact isOpen_range_inr

theorem missSet_measurable (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address)
    (E : Finset S12.Address) : MeasurableSet (missSet c b i a E) := by
  have hcont : Measurable fun x : BlockJoint c => continuation c b i x a :=
    (measurable_pi_apply a).comp (measurable_continuation c b i)
  have h1 : MeasurableSet {x : BlockJoint c | continuation c b i x a ≠ .inl ()} := by
    have h : {x : BlockJoint c | continuation c b i x a ≠ .inl ()} =
        (fun x : BlockJoint c => continuation c b i x a) ⁻¹' range Sum.inr := by
      ext x; simp only [mem_ofPred_eq, mem_preimage]; cases continuation c b i x a <;> simp
    rw [h]; exact hcont measurableSet_range_inr
  have h2 : ∀ e, MeasurableSet {x : BlockJoint c |
      P967.nodePath (continuation c b i x a) = P967.nodePath (x.1 e)} := fun e =>
    measurableSet_eq_fun (P967.nodePath_continuous.measurable.comp hcont)
      (P967.nodePath_continuous.measurable.comp ((measurable_pi_apply e).comp measurable_fst))
  have h : missSet c b i a E = {x : BlockJoint c | continuation c b i x a ≠ .inl ()} ∩ ⋂ e ∈ E,
      {x : BlockJoint c | P967.nodePath (continuation c b i x a) = P967.nodePath (x.1 e)}ᶜ := by
    ext x; simp [missSet]
  rw [h]
  exact h1.inter (Finset.measurableSet_biInter E fun e _ => (h2 e).compl)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {ω : Ω} {m : MosaicMarks}
  {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {a : S12.Address}

/-- One sample at which the chart is realized at all large sizes. -/
theorem sample_reach (F : LocalReaders) (H : P1665.Nice p ω m)
    (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (b : Fin c.blocks) (i : ℕ) (ha : a ≠ []) : ∃ E : Finset S12.Address, ∀ᶠ j in atTop,
      finiteJointAt p F c j (ω, m) ∉ missSet c b i a E := by
  obtain ⟨E, hE⟩ := P1665.block_reach H hr b i a
  refine ⟨E, hE.mono fun j h hmiss => ?_⟩
  obtain ⟨h1, h2⟩ := hmiss
  rw [finite_continuation] at h1 h2
  cases hd : finiteEntry p c b j i (ω, m) with
  | none => rw [hd] at h1; exact h1 rfl
  | some d =>
    rw [hd] at h1 h2
    simp only [Option.map_some, Option.getD_some, callerTree] at h1 h2
    cases he : descendCaller (p.finite j ω).2.1 d a with
    | none => rw [he] at h1; exact h1 rfl
    | some d' =>
      obtain ⟨e, h3, d'', h4, h5⟩ := h d hd (.inl ha) d' he
      refine h2 e h3 ?_
      rw [he]
      change _ = P967.nodePath (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) e)
      simp only [finitePrimary, h4]
      exact h5

/-- The exceptional samples of size number j. -/
def Miss (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode) (b : Fin c.blocks) (bound i : ℕ)
    (a : S12.Address) (E : Finset S12.Address) (j : ℕ) : Set (Ω × MosaicMarks) :=
  finiteJointAt p F c j ⁻¹' missSet c b i a E ∩ finiteChartEvent p c bound j

theorem Miss.mono {bound j : ℕ} {E E' : Finset S12.Address} (h : E ⊆ E') :
    Miss p F c b bound i a E' j ⊆ Miss p F c b bound i a E j := fun _ hz => ⟨missSet_anti h hz.1, hz.2⟩

/-- A good sample is exceptional at finitely many sizes only. -/
theorem sample_good (F : LocalReaders) (H : P1665.Nice p ω m) (g : P966.Fine p ω m) (bound : ℕ) (b : Fin c.blocks)
    (i : ℕ) (ha : a ≠ []) : ∃ N, ∀ j ≥ N, (ω, m) ∉ Miss p F c b bound i a (P1665.firsts N) j := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ n, ∃ᶠ j in atTop, (ω, m) ∈ Miss p F c b bound i a (P1665.firsts n) j := fun n => by
    refine frequently_atTop.2 fun M => ?_
    obtain ⟨j, hj, h⟩ := hcon (max n M)
    exact ⟨j, (le_max_right _ _).trans hj, Miss.mono (P1665.firsts_mono (le_max_left _ _)) h⟩
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently hfr
  obtain ⟨E, hE⟩ := sample_reach (p := P966.sub p ω φ) (c := c) (fun j => F (φ j)) (H.sub g hφ.tendsto_atTop)
    (Eventually.of_forall fun j => (hbad j).2.2) b i ha
  obtain ⟨n, hn⟩ := P1665.firsts_cover E
  obtain ⟨j, hj, hge⟩ := (hE.and (eventually_ge_atTop n)).exists
  exact hj (missSet_anti (hn.trans (P1665.firsts_mono hge)) (hbad j).1)

/-- **Finitely many addresses are enough**, up to small mass, uniformly in the size. -/
theorem miss_small (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsMarkedPrimaryExtraction p) (hm : ∀ j, Measurable (finiteJointAt p F c j)) (b : Fin c.blocks)
    (bound i : ℕ) (ha : a ≠ []) {η : ℝ≥0∞} (hη : 0 < η) : ∃ E : Finset S12.Address, ∀ᶠ j in atTop,
      finiteChartMeasure p c bound j (finiteJointAt p F c j ⁻¹' missSet c b i a E) ≤ η := by
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  obtain ⟨ν, hν, hac, hle⟩ := P1665.chart_dominated p c bound
  let T : ℕ → Set (Ω × MosaicMarks) := fun N => ⋃ j ≥ N, Miss p F c b bound i a (P1665.firsts N) j
  have hE := fun j => P1115.event_measurable p c bound j (hp.1.2.1 j).2.1
  have hT : ∀ N, MeasurableSet (T N) := fun N => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    ((hm j) (missSet_measurable c b i a _)).inter (hE j)
  have hanti : Antitone T := fun M N h z hz => by
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨j, le_trans h hj, Miss.mono (P1665.firsts_mono h) hz⟩
  have hnull : ν (⋂ N, T N) = 0 := by
    refine hac (measure_mono_null
      (t := {z | ¬ ∃ N, ∀ j ≥ N, z ∉ Miss p F c b bound i a (P1665.firsts N) j}) ?_ ?_)
    · rintro z hz ⟨N, hN⟩
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hz N)
      exact hN j hj h
    · refine ae_iff.1 ?_
      filter_upwards [P1341.ready_ae h1 h3 hp, P1665.ends_ae h1 h3 hp, P966.fine_ae h1 h3 hp] with z k1 k2 k3
      exact sample_good F ⟨k1.good, k1.dense, k1.neutral, k2, k1.bit⟩ k3 bound b i ha
  have hlim : Tendsto (fun N => ν (T N)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (fun N => (hT N).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  obtain ⟨N, hN⟩ := (hlim.eventually (Iic_mem_nhds hη)).exists
  refine ⟨P1665.firsts N, (eventually_ge_atTop N).mono fun j hj => ?_⟩
  calc _ = finiteChartMeasure p c bound j (Miss p F c b bound i a (P1665.firsts N) j) := by
        unfold finiteChartMeasure
        rw [Measure.restrict_apply' (hE j), Measure.restrict_apply' (hE j), Miss, inter_assoc, inter_self]
    _ ≤ ν (Miss p F c b bound i a (P1665.firsts N) j) := hle j _
    _ ≤ ν (T N) := measure_mono (subset_iUnion₂_of_subset j hj subset_rfl)
    _ ≤ η := hN

end CriticalFK.P1562
