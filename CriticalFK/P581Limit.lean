import CriticalFK.P581Weak
import CriticalFK.P581Levels
import CriticalFK.P580Shape
import CriticalFK.P577Support
import CriticalFK.P574Assemble

/-! P581: the late samples whose joint reading is close to a limit reading, as a filter. A property
of the limit readings is proved along this filter, and a success which is eventual along the filter
at almost every limit reading has typical probability tending to one (pp. 182--184, 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

abbrev Point (c : S20.ScaleParameters) := (HelperSample × (Fin c.moment → ℤ)) × ℤ

/-- The support of the typical law: right size, bad bases, right levels. -/
def Supp (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (n : ℕ) : Set (Point c) :=
  {z | z.2 ∈ S20.logLevels c (s n) ∧ z.1.1.main.1 = (s n).p ∧
    ∀ a, z.1.2 a ∈ mainBad c buffers (s n) (interval n) z.1.1.main}

theorem lifted_supp (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      x.1.main.1 = (s n).p ∧ ∀ a, x.2 a ∈ mainBad c buffers (s n) (interval n) x.1.main := by
  have hm := (P572.HelperProbability_of c.moment (s n).p).2
  have : IsProbabilityMeasure (helperLaw c.moment (s n).p) := (P572.HelperProbability_of _ _).1
  have hsize : ∀ᵐ z ∂helperLaw c.moment (s n).p, z.main.1 = (s n).p := by
    apply (ae_map_iff (measurable_of_countable HelperSample.main).aemeasurable
      (show MeasurableSet {z : FiniteBalancedSample | z.1 = (s n).p} from .of_discrete)).1
    rw [hm]
    exact P577.finite_size _
  have hpos : helperLaw c.moment (s n).p
      (S20.liftEvent c (helperExperiment c buffers s interval) n) ≠ 0 := by
    have h := hf n
    rw [← hm, Measure.map_apply (measurable_of_countable _) .of_discrete] at h
    exact ne_of_gt ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le h)
  have h1 : ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      x.1 ∈ S20.liftEvent c (helperExperiment c buffers s interval) n ∧
        ∀ a, x.2 a ∈ mainBad c buffers (s n) (interval n) x.1.main :=
    P395.lift_support (P := helperLaw c.moment (s n).p) .of_discrete (fun _ => .of_discrete) hpos
  have h2 : ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      x.1.main.1 = (s n).p := by
    change ∀ᵐ x ∂S20.badAddressLift (helperLaw c.moment (s n).p)
      (S20.liftEvent c (helperExperiment c buffers s interval) n) _ _, _
    rw [P395.lift_eq_withDensity (.of_discrete) (fun _ => .of_discrete) hpos]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (Measure.quasiMeasurePreserving_fst.ae hsize)
  exact h2.and (h1.mono fun x hx => hx.2)

theorem supp_null (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval) :
    Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n
      (Supp c buffers s interval n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨_,_,h⟩ := P574.lifted_bound hs (P574.liftFacts c buffers s interval hs hf)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [typical_level (h.mono fun n h => h.2.1)] with n h
  rw [h, Finset.sum_eq_zero, mul_zero]
  intro i hi
  refine measure_mono_null ?_ (ae_iff.1 (lifted_supp hf n))
  intro x hx hx'
  exact hx ⟨hi,hx'.1,hx'.2⟩

/-- Every base of the support is deep inside the segment, on the scale of the units. -/
theorem supp_placed (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (j : ℕ) {K : ℝ}
    (hK : 1 ≤ K) : ∀ᶠ n in atTop, ∀ z ∈ Supp c buffers s interval n, ∀ a,
      ((z.1.2 a).toNat : ℤ) = z.1.2 a ∧
      P580.Placed z.1.1.main ((z.1.2 a).toNat : ℤ) j (levelTime c (s n) z.2)
        (levelPerimeter c (s n) z.2) K := by
  have hK0 : 0 < K := by linarith
  filter_upwards [levelTime_large hs 1, time_small hs (S20.windowOuter j),
    perimeter_bounds hs hK0] with n h1 h2 h4 z hz a
  obtain ⟨hi,hp,hbad⟩ := hz
  obtain ⟨u,hu,he⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hbad a)).1
  obtain ⟨-,h6,h7⟩ := (Finset.mem_filter.1 hu).2.1
  have h8 : 0 ≤ S19.timeWidth (s n).T (c.exponents.a * (s n).N) :=
    mul_nonneg (T_nonneg _) (Real.exp_pos _).le
  have h9 : S19.timeWidth (s n).T (c.exponents.a * (s n).N) ≤
      buffers.strip * S19.timeWidth (s n).T (c.exponents.a * (s n).N) :=
    le_mul_of_one_le_left h8 hb.2.2
  have hlife : (finiteBalancedGeometry buffers.red z.1.1.main).lifetime = z.1.1.main.word.length := by
    have h10 : 0 < (finiteBalancedGeometry buffers.red z.1.1.main).lifetime := by
      have : (0:ℝ) ≤ u := Nat.cast_nonneg u
      linarith
    unfold finiteBalancedGeometry Coloured.drawing at h10 ⊢
    cases hJ : Coloured.joinedAt buffers.red z.1.1.main.disk.1 with
    | none => simp [hJ, emptySegmentGeometry] at h10
    | some J => rfl
  rw [hlife] at h7
  have hz : z.1.2 a = (u:ℤ) := he.symm
  have h10 := h2 _ hi
  rw [hz, Int.toNat_natCast]
  refine ⟨rfl, ⟨h1 _ hi, hK.trans (h4 _ hi).1, ?_, ?_, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith
  · rw [hp]; exact (h4 _ hi).2

/-- Late samples of the support with a reading close to `x`. -/
def near (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (x : PassageArray c.moment) : Filter (ℕ × Point c) :=
  comap (fun p => (passageReading c (s p.1) p.2, p.1)) (𝓝 x ×ˢ atTop) ⊓
    𝓟 {p | p.2 ∈ Supp c buffers s interval p.1}

theorem near_iff {x : PassageArray c.moment} {Q : ℕ × Point c → Prop} :
    (∀ᶠ p in near c buffers s interval x, Q p) ↔ ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ z,
      passageReading c (s n) z ∈ U → z ∈ Supp c buffers s interval n → Q (n,z) := by
  rw [near, eventually_inf_principal, eventually_comap, eventually_prod_iff]
  constructor
  · rintro ⟨pa,ha,pb,hb,h⟩
    exact ⟨{y | pa y}, ha, hb.mono fun n hn z hz hS => h hz hn (n,z) rfl hS⟩
  · rintro ⟨U,hU,h⟩
    refine ⟨(· ∈ U), hU, _, h, ?_⟩
    rintro y hy n hn ⟨m,z⟩ e hS
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hn z hy hS

theorem near_ev {Q : ℕ → Point c → Prop}
    (h : ∀ᶠ n in atTop, ∀ z ∈ Supp c buffers s interval n, Q n z) (x : PassageArray c.moment) :
    ∀ᶠ p in near c buffers s interval x, Q p.1 p.2 :=
  near_iff.2 ⟨univ, univ_mem, h.mono fun _ hn z _ hz => hn z hz⟩

theorem near_reading (x : PassageArray c.moment) :
    Tendsto (fun p => passageReading c (s p.1) p.2) (near c buffers s interval x) (𝓝 x) :=
  (tendsto_fst.comp tendsto_comap).mono_left inf_le_left

section Extraction
variable (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
  {ν : Measure (PassageArray c.moment)} (hν : IsPassageExtraction c buffers s interval id ν)
include hs hf hν

/-- Almost every limit reading is a limit of late readings. -/
theorem near_neBot : ∀ᵐ x ∂ν, (near c buffers s interval x).NeBot := by
  have h : ν {x | ¬ (near c buffers s interval x).NeBot} = 0 := by
    refine P580.null_of_local (I := Unit)
      (μ := fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n)
      (P574.typical_prob hs (P574.liftFacts c buffers s interval hs hf))
      (f := fun n => passageReading c (s n)) (fun n => measurable_of_countable _) hν.2.1 hν.2.2
      (fun _ n => (Supp c buffers s interval n)ᶜ) (fun _ => supp_null hs hf) _ fun x hx => ⟨(), ?_⟩
    have h1 : ∀ᶠ p in near c buffers s interval x, False := by
      rw [mem_ofPred_eq, not_neBot] at hx
      rw [hx]; exact eventually_bot
    obtain ⟨U,hU,h2⟩ := near_iff.1 h1
    exact ⟨U,hU,h2.mono fun n hn z hz hS => hn z hz hS⟩
  exact h

/-- An eventual success near almost every limit reading. -/
theorem full_near {I : Type*} [Countable I] (G : I → ℕ → Set (Point c))
    (hG : ∀ e, Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n (G e n))
      atTop (𝓝 0)) (S : ℕ → Set (Point c))
    (h : ∀ᵐ x ∂ν, ∃ e, ∀ᶠ p in near c buffers s interval x, p.2 ∉ G e p.1 → p.2 ∈ S p.1) :
    Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n (S n)ᶜ) atTop (𝓝 0) := by
  refine full_of_local (P574.typical_prob hs (P574.liftFacts c buffers s interval hs hf))
    (f := fun n => passageReading c (s n)) (fun n => measurable_of_countable _) hν.2.1 hν.2.2
    (fun e n => G e n ∪ (Supp c buffers s interval n)ᶜ) (fun e => ?_) S (h.mono ?_)
  · have h1 := (hG e).add (supp_null hs hf)
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => measure_union_le _ _
  · rintro x ⟨e,h⟩
    obtain ⟨U,hU,h1⟩ := near_iff.1 h
    refine ⟨e,U,hU,h1.mono fun n hn z hz => ?_⟩
    by_cases h2 : z ∈ Supp c buffers s interval n
    · by_cases h3 : z ∈ G e n
      · exact Or.inr (Or.inl h3)
      · exact Or.inl (hn z hz h2 h3)
    · exact Or.inr (Or.inr h2)

theorem ae_shift {Q : PassageArray c.moment → Prop} (h : ∀ᵐ x ∂ν, Q x) (m : ℕ) :
    ∀ᵐ x ∂ν, Q (shift^[m] x) := by
  have hT : MeasurePreserving shift ν ν := ⟨continuous_shift.measurable, shift_invariant hs hf hν⟩
  exact (hT.iterate m).quasiMeasurePreserving.ae h

end Extraction

end CriticalFK.P581
