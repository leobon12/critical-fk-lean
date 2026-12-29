import CriticalFK.P580Scales
import CriticalFK.P580Shape
import CriticalFK.P577Support
import CriticalFK.P574Assemble
import CriticalFK.P574Facts
import CriticalFK.P572

/-! Bad addresses are deep inside the segment on the scale of the units. No realization
statement is used: the empty geometry has no tested time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

def Deep (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (n : ℕ) : Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) :=
  {z | z.2 ∈ S20.logLevels c (s n) ∧ z.1.1.main.1 = (s n).p ∧
    ∀ a, z.1.2 a ∈ mainBad c buffers (s n) (interval n) z.1.1.main}

theorem lifted_deep (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      x.1.main.1 = (s n).p ∧ ∀ a, x.2 a ∈ mainBad c buffers (s n) (interval n) x.1.main := by
  have hm := (P572.HelperProbability_of c.moment (s n).p).2
  have : IsProbabilityMeasure (helperLaw c.moment (s n).p) :=
    (P572.HelperProbability_of c.moment (s n).p).1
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
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_fst.ae hsize)
  exact h2.and (h1.mono fun x hx => hx.2)

theorem deep_null (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval) :
    ∀ᶠ n in atTop, S20.typicalLaw c (helperExperiment c buffers s interval) n
      (Deep c buffers s interval n)ᶜ = 0 := by
  obtain ⟨_,_,h⟩ := lifted_bound hs (liftFacts c buffers s interval hs hf)
  filter_upwards [h] with n h
  have := h.2.1
  rw [typical_apply _ _ .of_discrete]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
  refine measure_mono_null ?_ (ae_iff.1 (lifted_deep hf n))
  intro x hx hx'
  exact hx ⟨hi,hx'.1,hx'.2⟩

/-- A bad address is a tested time of a genuine segment. -/
lemma bad_tested (hb : buffers.Admissible) {S : S20.LargeParameters} {m : ℕ}
    {z : FiniteBalancedSample} {t : ℤ} (h : t ∈ mainBad c buffers S m z) :
    0 ≤ t ∧ S19.timeWidth S.T (c.exponents.a * S.N) < t ∧
      (t:ℝ) < z.word.length - S19.timeWidth S.T (c.exponents.a * S.N) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 h).1
  obtain ⟨-,h6,h7⟩ := (Finset.mem_filter.1 hu).2.1
  have h8 : 0 ≤ S19.timeWidth S.T (c.exponents.a * S.N) :=
    mul_nonneg (P580.T_nonneg _) (Real.exp_pos _).le
  have h9 : S19.timeWidth S.T (c.exponents.a * S.N) ≤
      buffers.strip * S19.timeWidth S.T (c.exponents.a * S.N) :=
    le_mul_of_one_le_left h8 hb.2.2
  have hu0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
  refine ⟨Int.natCast_nonneg u,?_,?_⟩
  · show _ < (((u:ℕ):ℤ):ℝ)
    push_cast; linarith
  · show (((u:ℕ):ℤ):ℝ) < _
    push_cast
    unfold finiteBalancedGeometry Coloured.drawing at h7
    split at h7
    · have : (u:ℝ) < 0 - buffers.strip * S19.timeWidth S.T (c.exponents.a * S.N) := h7
      linarith
    · have : (u:ℝ) < z.word.length - buffers.strip * S19.timeWidth S.T (c.exponents.a * S.N) := h7
      linarith

theorem deep_placed (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (j : ℕ) {K : ℝ}
    (hK : 1 ≤ K) (R : ℝ) : ∀ᶠ n in atTop, ∀ z ∈ Deep c buffers s interval n, ∀ a,
      ((z.1.2 a).toNat : ℤ) = z.1.2 a ∧
      P580.Placed z.1.1.main ((z.1.2 a).toNat : ℤ) j (levelTime c (s n) z.2)
        (levelPerimeter c (s n) z.2) K ∧ R ≤ levelTime c (s n) z.2 := by
  have hK0 : 0 < K := by linarith
  filter_upwards [P580.levelTime_large hs 1, P580.levelTime_large hs R,
    P580.time_small hs (S20.windowOuter j), P580.perimeter_bounds hs hK0]
    with n h1 h1' h2 h4 z hz a
  obtain ⟨hi,hp,hbad⟩ := hz
  obtain ⟨h5,h6,h7⟩ := bad_tested hb (hbad a)
  have h10 := h2 _ hi
  have ht : ((z.1.2 a).toNat : ℤ) = z.1.2 a := Int.toNat_of_nonneg h5
  rw [ht]
  refine ⟨rfl, ⟨h1 _ hi, hK.trans (h4 _ hi).1, ?_, ?_, ?_⟩, h1' _ hi⟩
  · linarith
  · linarith
  · rw [hp]; exact (h4 _ hi).2

end CriticalFK.P576
