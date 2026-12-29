import CriticalFK.P1592Area

/-! P1592: area and tree up to a given depth: the claim which is carried through the induction, and the limit laws as a kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

/-- Area and tree. -/
abbrev Pair := ℝ≥0∞ × S12.PrimaryInput

theorem good_pair : Good Pair := (good_of ℝ≥0∞).prod good_input

/-- The tree up to the depth `d`. -/
def cutTree (d : ℕ) (t : S12.PrimaryInput) : S12.PrimaryInput := fun a => if a.length < d then t a else .inl ()

theorem cutTree_continuous (d : ℕ) : Continuous (cutTree d) := continuous_pi fun a => by
  unfold cutTree
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

theorem cutTree_measurable (d : ℕ) : Measurable (cutTree d) := measurable_pi_iff.2 fun a => by
  unfold cutTree
  split_ifs
  · exact measurable_pi_apply a
  · exact measurable_const

/-- Area and cut tree of an entry. -/
def readE (d : ℕ) (P : ℝ) (m : EntryMode) (v : S08.Filling × Seeds) : Pair := (area P v, cutTree d (entryTree P v.1 v.2 m))

theorem readE_joint (d : ℕ) (P : ℝ) : Measurable fun z : (S08.Filling × Seeds) × EntryMode => readE d P z.2 z.1 := by
  have h1 : Measurable fun z : (S08.Filling × Seeds) × EntryMode => area P z.1 := (area_measurable P).comp measurable_fst
  have h2 := (cutTree_measurable d).comp (entryTree_measurable P)
  exact h1.prodMk h2

theorem readE_measurable (d : ℕ) (P : ℝ) (m : EntryMode) : Measurable (readE d P m) := by
  have h : Measurable fun v : S08.Filling × Seeds => (v, m) := measurable_id.prodMk measurable_const
  have h2 := (readE_joint d P).comp h
  exact h2

def cutLaw (d : ℕ) (P : ℝ) (n : ℕ) (m : EntryMode) : Measure Pair := (freshDisk (some n)).map (readE d P m)

instance cutLaw_prob (d : ℕ) (P : ℝ) (n : ℕ) (m : EntryMode) : IsProbabilityMeasure (cutLaw d P n m) :=
  prob_map (freshDisk_probability (some n)) (readE_measurable d P m)

structure IsLim (d : ℕ) (r : ℝ) (m : EntryMode) (e : EntryExtra) (ν : Measure Pair) : Prop where
  prob : IsProbabilityMeasure ν
  lim : ∀ P n m', Near P n m' r m e → ∀ g : Pair →ᵇ ℝ,
    Tendsto (fun j => ∫ t, g t ∂cutLaw d (P j) (n j) (m' j)) atTop (𝓝 (∫ t, g t ∂ν))

/-- The claim of the induction. -/
def Deep (d : ℕ) : Prop := ∀ m e, Reg m e → ∀ r : ℝ, 0 < r → ∃ ν, IsLim d r m e ν

theorem claim_of {d : ℕ} (h : Deep d) : Claim d := by
  intro m e hm r hr
  obtain ⟨ν, hν, hl⟩ := h m e hm r hr
  refine ⟨ν.map Prod.snd, prob_map hν measurable_snd, fun P n m' ht I hI f => ?_⟩
  obtain ⟨_, _, _⟩ := good_slot
  have hc : Continuous fun z : Pair => look I z.2 := continuous_pi fun a => (continuous_apply _).comp continuous_snd
  have h1 := hl P n m' ⟨ht.scale, ht.size, ht.mode, fun _ => ht.extra⟩ (f.compContinuous ⟨_, hc⟩)
  have mf : Measurable fun t : S12.PrimaryInput => f (look I t) := f.continuous.measurable.comp (look_measurable I)
  rw [im measurable_snd mf]
  refine h1.congr fun j => ?_
  unfold cutLaw entryLaw
  have m1 : Measurable fun v : S08.Filling × Seeds => entryTree (P j) v.1 v.2 (m' j) :=
    (entryTree_measurable (P j)).comp (measurable_id.prodMk measurable_const)
  have m2 : Measurable fun z : Pair => f (look I z.2) := mf.comp measurable_snd
  rw [im m1 mf]
  refine (im (readE_measurable d (P j) (m' j)) m2).trans (integral_congr_ae (.of_forall fun v => ?_))
  simp only
  congr 1
  funext a
  change cutTree d _ _ = _
  exact ite_eq_left (hI a a.2)

theorem const_near {r : ℝ} (hr : 0 < r) {m : EntryMode} {e : EntryExtra} (hm : Reg m e) :
    Near (fun j => (j : ℝ) + 1) (fun j => ⌈r * ((j : ℝ) + 1)⌉₊) (fun _ => m) r m e :=
  ⟨(sizes hr).1, (sizes hr).2, tendsto_const_nhds, fun hb => by rw [extra_eq hm hb]; exact tendsto_const_nhds⟩

/-- The area under the limit law. -/
theorem IsLim.area {d : ℕ} {r : ℝ} {m : EntryMode} {e : EntryExtra} {ν : Measure Pair} (h : IsLim d r m e ν) (hr : 0 < r)
    (hm : Reg m e) : ν.map Prod.fst = discLaw r := by
  have := h.prob
  have := prob_map h.prob (measurable_fst (α := ℝ≥0∞) (β := S12.PrimaryInput))
  refine law_ext (good_of ℝ≥0∞) fun g => ?_
  have h1 := h.lim _ _ _ (const_near hr hm) (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
  rw [im measurable_fst g.continuous.measurable]
  refine tendsto_nhds_unique h1 ((area_limit (sizes hr).1 hr (sizes hr).2 g).congr fun j => ?_)
  exact (im (readE_measurable d _ m) (g.continuous.measurable.comp measurable_fst)).symm

/-- Size, mode and position of the labels. -/
abbrev Data := ℝ × EntryMode × EntryExtra

def regData : Set Data := {x | Reg x.2.1 x.2.2 ∧ 0 < x.1}

theorem regData_measurable : MeasurableSet regData := by
  have h : regData = (fun x : Data => ((.inr x.1, x.2) : Entry)) ⁻¹' regular := by
    ext x
    refine ⟨fun h => ?_, fun h => (reg_of h rfl).symm⟩
    obtain h1 | ⟨-, h2⟩ := h.1
    · cases h1
    · exact .inr ⟨⟨x.1, h.2, rfl⟩, h2⟩
  rw [h]
  obtain ⟨_, _, _⟩ := good_entry
  exact ((measurable_inr.comp measurable_fst).prodMk measurable_snd) regular_gdelta.measurableSet

theorem mean_measurable (d j : ℕ) (g : Pair →ᵇ ℝ) :
    Measurable fun x : Data => ∫ t, g t ∂cutLaw d ((j : ℝ) + 1) ⌈x.1 * ((j : ℝ) + 1)⌉₊ x.2.1 := by
  obtain ⟨_, _, _⟩ := good_pair
  have h : ∀ n, Measurable fun m : EntryMode => ∫ t, g t ∂cutLaw d ((j : ℝ) + 1) n m := fun n => by
    have := freshDisk_probability (some n)
    have h0 := (readE_joint d ((j : ℝ) + 1)).comp (measurable_swap (α := EntryMode) (β := S08.Filling × Seeds))
    have h1 := g.continuous.measurable.comp h0
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := freshDisk (some n))).measurable
    have e : (fun m : EntryMode => ∫ t, g t ∂cutLaw d ((j : ℝ) + 1) n m) =
        fun m => ∫ v, g (readE d ((j : ℝ) + 1) m v) ∂freshDisk (some n) :=
      funext fun m => im (readE_measurable d _ m) g.continuous.measurable
    rw [e]
    exact h2
  have h3 := measurable_from_prod_countable_right (f := fun z : ℕ × EntryMode => ∫ t, g t ∂cutLaw d ((j : ℝ) + 1) z.1 z.2) h
  have h4 : Measurable fun x : Data => (⌈x.1 * ((j : ℝ) + 1)⌉₊, x.2.1) :=
    (Nat.measurable_ceil.comp (measurable_fst.mul_const _)).prodMk (measurable_fst.comp measurable_snd)
  exact h3.comp h4

/-- **The limit laws as a kernel.** -/
theorem kernel_of {d : ℕ} (h : Deep d) : ∃ K : Kernel Data Pair, IsMarkovKernel K ∧ ∀ r m e, Reg m e → 0 < r → IsLim d r m e (K (r, m, e)) := by
  let κ : Data → Measure Pair := fun x => if hx : x ∈ regData then (h x.2.1 x.2.2 hx.1 x.1 hx.2).choose else
    Measure.dirac (0, S12.emptyPrimary)
  have hκ : ∀ x (hx : x ∈ regData), IsLim d x.1 x.2.1 x.2.2 (κ x) := fun x hx => by
    simp only [κ, hx, dite_true]
    exact (h x.2.1 x.2.2 hx.1 x.1 hx.2).choose_spec
  have hp : ∀ x, IsProbabilityMeasure (κ x) := fun x => by
    by_cases hx : x ∈ regData
    · exact (hκ x hx).prob
    · simp only [κ, hx, dite_false]; infer_instance
  have hm : Measurable κ := by
    refine measurable_laws good_pair hp fun g => ?_
    refine measurable_of_tendsto_metrizable (f := fun j x => if x ∈ regData then
      ∫ t, g t ∂cutLaw d ((j : ℝ) + 1) ⌈x.1 * ((j : ℝ) + 1)⌉₊ x.2.1 else g (0, S12.emptyPrimary))
      (fun j => Measurable.ite regData_measurable (mean_measurable d j g) measurable_const)
      (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ regData
    · simp only [hx, ite_true]
      exact (hκ x hx).lim _ _ _ (const_near hx.2 hx.1) g
    · simp only [hx, ite_false, κ, dite_false]
      obtain ⟨_, _, _⟩ := good_pair
      rw [integral_dirac' _ _ g.continuous.measurable.stronglyMeasurable]
      exact tendsto_const_nhds
  exact ⟨⟨κ, hm⟩, ⟨hp⟩, fun r m e h1 h2 => hκ (r, m, e) ⟨h1, h2⟩⟩

end CriticalFK.P1592
