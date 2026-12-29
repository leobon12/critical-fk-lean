import CriticalFK.P1985Null
import CriticalFK.P1955
import CriticalFK.P1956
import CriticalFK.P1960Defs
import CriticalFK.P1893Plan

/-! P1985: **almost all scales are typical**, `P1893.Gap5`. The relations with least values of the sweeps, and the assembly. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1985
open I01 P1923 P1956 P1893

variable {c : FiniteChartCode} {P : ℕ → ℝ} {R₀ : Measure ChartScales}

/-- Scales with positive durations and without a jump at a duration. -/
def Quiet (c : FiniteChartCode) (s : ChartScales) : Prop := ∀ i < c.key.schema.sweeps, 0 < s.2.1 i ∧
  ∀ (a : Fin 2) (t : ℝ≥0), (t : ℝ) = s.2.1 i → leap (s.2.2 i) a t = 0

/-- A combination of first coordinates and least values. -/
def comb (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (e : Fin c.key.schema.sweeps → Fin 2 → ℝ) (s : ChartScales) : ℝ :=
  lin c w s + ∑ i, ∑ a, e i a * runMin s i a

theorem comb_continuous (w : Fin c.firsts → ℝ) (e : Fin c.key.schema.sweeps → Fin 2 → ℝ) {s : ChartScales} (hs : Quiet c s) :
    ContinuousAt (comb c w e) s := by
  refine (lin_continuous c w).continuousAt.add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => ?_)
  exact tendsto_const_nhds.mul (runMin_continuous c s i.val a (hs i.val i.isLt).1 ((hs i.val i.isLt).2 a))

/-- **A relation in which a least value occurs has mass 0.** -/
theorem minima_null (hc : c.Separable) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) (w : Fin c.firsts → ℝ)
    {e : Fin c.key.schema.sweeps → Fin 2 → ℝ} (he : e ≠ 0) (q : ℝ) : R₀ {s | Quiet c s ∧ comb c w e s = q} = 0 := by
  refine null_of hP1 hP hR fun τ hτ => ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 he
  obtain ⟨δ, ζ, P₀, hδ, hζ, H⟩ := word_small c hc hτ
  obtain ⟨η, P₁, hη, L⟩ := low_layer hδ (e i₀) hi₀ hζ
  refine ⟨interior {s | |comb c w e s - q| < η}, isOpen_interior, fun s hs => ?_, max P₀ P₁, fun p hp hp1 => ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine ((comb_continuous w e hs.1).sub continuousAt_const).abs (gt_mem_nhds ?_)
    change |comb c w e s - q| < η
    rw [hs.2, sub_self, abs_zero]; exact hη
  · refine (measure_mono fun k hk => ?_).trans (H p ((le_max_left _ _).trans hp) hp1
      (fun Y u => |form c w p Y + ∑ i : Fin c.key.schema.sweeps, ∑ a, e i a * (low (u i.val) a / p) - q| < η) i₀.val i₀.isLt fun Y u z => ?_)
    · have hk : |comb c w e (keyScales c p k) - q| < η := by
        have h' := interior_subset (mem_ofPred_eq ▸ hk : keyScales c p k ∈ interior {s | |comb c w e s - q| < η})
        exact h'
      unfold comb at hk
      simp only [form_eq, runMin_key c hp1 k (Fin.isLt _)] at hk
      exact hk
    · refine (layer_mono (fun v hv => ?_) z).trans (L p ((le_max_right _ _).trans hp) hp1
        (form c w p Y + ∑ i ∈ Finset.univ.erase i₀, ∑ a, e i a * (low (u i.val) a / p) - q) z)
      refine ⟨low v, low_spec v, ?_⟩
      rw [sum_update (fun i v => ∑ a, e i a * (low v a / p)) u i₀ v] at hv
      refine lt_of_eq_of_lt (congrArg abs ?_) hv
      ring

/-- Almost all scales are quiet. -/
theorem quiet_ae (hc : c.Separable) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) : ∀ᵐ s ∂(R₀), Quiet c s := by
  have h1 : ∀ᵐ s ∂(R₀), ∀ i : Fin c.key.schema.sweeps, s.2.1 i.val ≠ 0 := ae_all_iff.2 fun i => by
    have he : (Pi.single i 1 : Fin c.key.schema.sweeps → ℝ) ≠ 0 := fun h => by simpa using congrFun h i
    have h := times_null hc hP1 hP hR he 0
    refine measure_mono_null (fun s hs => ?_) h
    have hs : s.2.1 i.val = 0 := not_not.1 hs
    change ∑ j, (Pi.single i 1 : Fin c.key.schema.sweeps → ℝ) j * s.2.1 j.val = 0
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), hs, mul_zero]
  have h2 : ∀ᵐ s ∂(R₀), ∀ i : ℕ, ¬ s.2.1 i < 0 := ae_all_iff.2 fun i => measure_mono_null (fun s hs => not_not.1 hs) (negative_null hP1 hP hR i)
  have h3 : ∀ᵐ s ∂(R₀), ∀ (i : Fin c.key.schema.sweeps) (x : {x : ℚ // 0 < x}), ¬ ∀ ε : ℝ, 0 < ε → s ∈ Near i.val x.1 ε :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun x =>
      measure_mono_null (fun s hs => not_not.1 hs) (near_null hc hP1 hP hR i.isLt (by exact_mod_cast x.2))
  filter_upwards [h1, h2, h3] with s h1 h2 h3 i hi
  refine ⟨lt_of_le_of_ne (not_lt.1 (h2 i)) (h1 ⟨i, hi⟩).symm, fun a t ht => ?_⟩
  by_contra h0
  obtain ⟨x, hx0, hx⟩ := exists_rat_btwn (abs_pos.2 h0)
  exact h3 ⟨i, hi⟩ ⟨x, by exact_mod_cast hx0⟩ fun ε hε => ⟨a, t, by linarith, by linarith, Or.inr (by linarith)⟩

theorem Gap5_of : CriticalFK.P1893.Gap5 := by
  intro c hc bound P hP1 hP R₀ hR
  have hq := quiet_ae hc hP1 hP hR
  have hz : centralForm c ≠ 0 := by
    obtain ⟨x, p, m, hx⟩ := P552.compilable_realized c hc.1
    exact P1960.central_ne hx
  have g1 : ∀ᵐ s ∂(R₀), lin c (centralForm c) s ≠ 0 :=
    measure_mono_null (fun s hs => not_not.1 hs) (P1955.Gap1_of c hc bound P hP1 hP _ hz R₀ hR)
  have g2 : ∀ᵐ s ∂(R₀), ¬ (s ∈ {s | lin c (centralForm c) s ≠ 0} \ Calm c) :=
    measure_mono_null (fun s hs => not_not.1 hs) ((P1956.Gap2_of c hc bound P hP1 hP).2 R₀ hR)
  have g3 : ∀ᵐ s ∂(R₀), ∀ (i : Fin c.key.schema.sweeps) (x : {x : ℚ // 0 < x}), ¬ ∀ ε : ℝ, 0 < ε → s ∈ Near i.val x.1 ε :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun x =>
      measure_mono_null (fun s hs => not_not.1 hs) (near_null hc hP1 hP hR i.isLt (by exact_mod_cast x.2))
  have g4 : ∀ᵐ s ∂(R₀), ∀ (e : Fin c.key.schema.sweeps → ℤ) (_ : e ≠ 0) (q : ℚ), ∑ i, (e i : ℝ) * s.2.1 i ≠ q :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun he => ae_all_iff.2 fun q =>
      measure_mono_null (fun s hs => not_not.1 hs) (times_null hc hP1 hP hR (e := fun i => (e i : ℝ))
        (fun h => he (funext fun i => Int.cast_eq_zero.1 (congrFun h i : (e i : ℝ) = 0))) q)
  have g5 : ∀ᵐ s ∂(R₀), ∀ (w : Fin c.firsts → ℤ) (e : Fin c.key.schema.sweeps → Fin 2 → ℤ) (_ : w ≠ 0 ∨ e ≠ 0) (q : ℚ),
      Quiet c s → comb c (fun i => (w i : ℝ)) (fun i a => (e i a : ℝ)) s ≠ q := by
    refine ae_all_iff.2 fun w => ae_all_iff.2 fun e => ae_all_iff.2 fun h => ae_all_iff.2 fun q => ?_
    by_cases he : e = 0
    · have hw : (fun i => (w i : ℝ)) ≠ 0 := fun h' => (h.resolve_right (not_not.2 he)) (funext fun i => Int.cast_eq_zero.1 (congrFun h' i : (w i : ℝ) = 0))
      refine measure_mono_null (fun s hs => ?_) (firsts_null hc hP1 hP hR hw q)
      obtain ⟨-, h2⟩ := Classical.not_imp.1 hs
      have h2 := not_not.1 h2
      rw [comb, he] at h2
      simpa using h2
    · refine measure_mono_null (fun s hs => ?_) (minima_null hc hP1 hP hR (fun i => (w i : ℝ)) (e := fun i a => (e i a : ℝ))
        (fun h' => he (funext fun i => funext fun a => Int.cast_eq_zero.1 (congrFun (congrFun h' i) a : (e i a : ℝ) = 0))) q)
      obtain ⟨h1, h2⟩ := Classical.not_imp.1 hs
      exact ⟨h1, not_not.1 h2⟩
  have key : ∀ᵐ s ∂(R₀), Generic c s := by
    filter_upwards [hq, g1, g2, g3, g4, g5] with s hq g1 g2 g3 g4 g5
    refine ⟨fun w e h q => g5 w e h q hq, g4, fun i hi => (hq i hi).1, fun i hi a t => ⟨(hq i hi).2 a t, fun ht => ⟨fun ε hε h0 he => ?_, fun κ hκ he => ?_⟩⟩⟩
    · exact g3 ⟨i, hi⟩ ⟨ε, by exact_mod_cast h0⟩ fun η hη => ⟨a, t, by linarith, by rw [he]; linarith, Or.inl (by rw [he]; linarith)⟩
    · have hκ0 : (0:ℝ) < κ := by exact_mod_cast hκ.1
      rcases lt_or_gt_of_ne g1 with h | h
      · have : (κ:ℝ) * lin c (centralForm c) s < 0 := mul_neg_of_pos_of_neg hκ0 h
        linarith [abs_nonneg (leap (s.2.2 i) a t)]
      · have hs : s ∈ Calm c := by_contra fun h' => g2 ⟨g1, h'⟩
        exact (hs.2 h i hi κ hκ a).1 t ht he
  exact key

end CriticalFK.P1985
#print axioms CriticalFK.P1985.Gap5_of
