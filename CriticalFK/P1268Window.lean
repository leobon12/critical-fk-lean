import CriticalFK.S20DefsObservations
import GMCTilings.Skorokhod.Topology
import MoT.S32L4H

/-! P1268: J1 evaluation at moving times, and the limit of a window plus its
offset read at one lattice index. -/
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1268
open S20

/-- J1 convergence gives convergence at moving times which tend to a continuity
time of one coordinate of the limit. -/
lemma eval_tendsto {z : ℕ → S08.VectorPath} {x : S08.VectorPath}
    (h : Tendsto z atTop (𝓝 x)) (a : Fin 2) {u : ℕ → ℝ≥0} {v : ℝ≥0}
    (hu : Tendsto u atTop (𝓝 v)) (hx : ContinuousAt (fun s => x s a) v) :
    Tendsto (fun n => z n (u n) a) atTop (𝓝 (x v a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  set η := min (δ / 2) (min (ε / 4) 1) with hη
  have hη0 : 0 < η := lt_min (half_pos hδ) (lt_min (by linarith) one_pos)
  have h1 : η ≤ δ / 2 := min_le_left _ _
  have h2 : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h η hη0 (v + 2),
    Metric.tendsto_nhds.mp hu η hη0] with n ⟨l, hl, hd⟩ hn
  have h4 := hl (l.symm (u n))
  rw [l.apply_symm_apply] at h4
  rw [NNReal.dist_eq] at hn
  have h5 := abs_le.mp h4
  have h6 := abs_lt.mp hn
  have h7 : l.symm (u n) ≤ v + 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  have h8 := hd _ h7
  rw [l.apply_symm_apply] at h8
  have h9 : dist (x (l.symm (u n)) a) (x v a) < ε / 2 := by
    apply hc
    rw [NNReal.dist_eq, abs_lt]
    constructor <;> linarith
  have h10 : dist (z n (u n) a) (x (l.symm (u n)) a) ≤ η :=
    (PiLp.dist_apply_le (z n (u n)) (x (l.symm (u n))) a).trans h8
  linarith [dist_triangle (z n (u n) a) (x (l.symm (u n)) a) (x v a)]

lemma coord_cadlag (x : S08.VectorPath) (a : Fin 2) : IsCadlag (fun s => x s a) :=
  x.cadlag.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) a).continuous

lemma countable_discontinuity (x : S08.VectorPath) (a : Fin 2) :
    {v | ¬ ContinuousAt (fun s => x s a) v}.Countable := by
  refine (MoT.S32L4.countable_jumps (coord_cadlag x a)).mono fun v hv => ?_
  rw [mem_ofPred_eq] at hv ⊢
  intro h
  refine hv ?_
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (coord_cadlag x a).isRightContinuous v⟩
  have := (coord_cadlag x a).tendsto_nhdsLT_leftLim v
  rwa [h] at this

lemma inner_pos (j : ℕ) : 0 < windowInner j := by unfold windowInner; positivity

/-- The state of the record at the absolute time `t`, read in the window `j`. -/
def value (w : TangentRecord) (j : ℕ) (b : S21.Bit) (t : ℝ) : EReal :=
  w.offsets j b.forward b.coordinate +
    ((w.windows j b.forward (Real.toNNReal (t - windowInner j)) b.coordinate : ℝ) : EReal)

/-- The left version of `value`. -/
def valueLeft (w : TangentRecord) (j : ℕ) (b : S21.Bit) (t : ℝ) : EReal :=
  w.offsets j b.forward b.coordinate +
    ((Function.leftLim (fun v => w.windows j b.forward v b.coordinate)
      (Real.toNNReal (t - windowInner j)) : ℝ) : EReal)

lemma add_coe_tendsto {α : Type*} {F : Filter α} (o : EReal) {f : α → ℝ} {y : ℝ}
    (h : Tendsto f F (𝓝 y)) :
    Tendsto (fun i => o + (f i : EReal)) F (𝓝 (o + (y : EReal))) :=
  (EReal.continuousAt_add (p := (o, (y : EReal))) (Or.inr (EReal.coe_ne_bot y))
    (Or.inr (EReal.coe_ne_top y))).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds ((continuous_coe_real_ereal.tendsto y).comp h))

lemma value_right (w : TangentRecord) (j : ℕ) (b : S21.Bit) {t : ℝ} (ht : windowInner j < t) :
    Tendsto (value w j b) (𝓝[>] t) (𝓝 (value w j b t)) := by
  refine add_coe_tendsto _ (((coord_cadlag (w.windows j b.forward) b.coordinate).isRightContinuous
    (Real.toNNReal (t - windowInner j))).tendsto.comp ?_)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto t).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Real.toNNReal_lt_toNNReal_iff (by linarith [mem_Ioi.mp hs])).mpr
      (by linarith [mem_Ioi.mp hs])

lemma value_left (w : TangentRecord) (j : ℕ) (b : S21.Bit) {t : ℝ} (ht : windowInner j < t) :
    Tendsto (value w j b) (𝓝[<] t) (𝓝 (valueLeft w j b t)) := by
  refine add_coe_tendsto _ (((coord_cadlag (w.windows j b.forward)
    b.coordinate).tendsto_nhdsLT_leftLim (Real.toNNReal (t - windowInner j))).comp ?_)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto t).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr (by linarith [mem_Iio.mp hs])

/-- Times at which the window `j` is not continuous. -/
def badTimes (w : TangentRecord) (j : ℕ) (b : S21.Bit) : Set ℝ :=
  {t | windowInner j < t ∧ ¬ ContinuousAt (fun v => w.windows j b.forward v b.coordinate)
    (Real.toNNReal (t - windowInner j))}

lemma badTimes_countable (w : TangentRecord) (j : ℕ) (b : S21.Bit) :
    (badTimes w j b).Countable := by
  refine ((countable_discontinuity (w.windows j b.forward) b.coordinate).image
    (fun v : ℝ≥0 => (v : ℝ) + windowInner j)).mono fun t ht => ?_
  exact ⟨_, ht.2, by simp [Real.coe_toNNReal _ (sub_pos.mpr ht.1).le]⟩

lemma windows_tendsto {ι : Type*} {F : Filter ι} {w : ι → TangentRecord} {w₀ : TangentRecord}
    (h : Tendsto w F (𝓝 w₀)) (j : ℕ) (b : Bool) :
    Tendsto (fun i => (w i).windows j b) F (𝓝 (w₀.windows j b)) := by
  have hc : Continuous (fun w : TangentRecord => (w.windows, w.offsets, w.oscillation)) :=
    continuous_induced_dom
  exact (((continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp hc))).tendsto w₀).comp h

lemma offsets_tendsto {ι : Type*} {F : Filter ι} {w : ι → TangentRecord} {w₀ : TangentRecord}
    (h : Tendsto w F (𝓝 w₀)) (j : ℕ) (b : Bool) (a : Fin 2) :
    Tendsto (fun i => (w i).offsets j b a) F (𝓝 (w₀.offsets j b a)) := by
  have hc : Continuous (fun w : TangentRecord => (w.windows, w.offsets, w.oscillation)) :=
    continuous_induced_dom
  exact (((continuous_apply a).comp ((continuous_apply b).comp ((continuous_apply j).comp
    (continuous_fst.comp (continuous_snd.comp hc))))).tendsto w₀).comp h

/-- An observed window at a lattice time is the increment of the integer path. -/
lemma window_at (X : IntegerPath) (t : ℤ) {r : ℝ} (hr : 0 < r) (P : ℝ) (j : ℕ) (b : Bool)
    (a : Fin 2) (k : ℕ) :
    (observeTangent X t r P).windows j b ((k : ℝ≥0) * Real.toNNReal (1 / r)) a =
      ((X (t + directionSign b * (⌊windowInner j * r⌋ + k)) a -
        X (t + directionSign b * ⌊windowInner j * r⌋) a : ℤ) : ℝ) / P := by
  have h0 : 0 < Real.toNNReal (1 / r) := Real.toNNReal_pos.mpr (by positivity)
  have hk : ⌊(k : ℝ≥0) * Real.toNNReal (1 / r) / Real.toNNReal (1 / r)⌋₊ = k := by
    rw [mul_div_cancel_right₀ _ h0.ne', Nat.floor_natCast]
  change (GMCTilings.stepPath _ _) _ a = _
  rw [GMCTilings.stepPath, dite_eq_left h0]
  simp only [GMCTilings.stepFun, hk]

lemma floor_ratio (x : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => (⌊x * r n⌋ : ℝ) / r n) atTop (𝓝 x) := by
  have h : Tendsto (fun n => x - 1 / r n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr : Tendsto
      (fun n => (1 : ℝ) / r n) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hr.eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hr.eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ hn).mpr (Int.floor_le _)

/-- A convergent sequence of observations, read at lattice times which
converge to a continuity time of the limit window. -/
theorem reading_tendsto {X : ℕ → IntegerPath} {t : ℕ → ℤ} {r P : ℕ → ℝ} {w : TangentRecord}
    (hr : Tendsto r atTop atTop)
    (hw : Tendsto (fun n => observeTangent (X n) (t n) (r n) (P n)) atTop (𝓝 w))
    (j : ℕ) (b : S21.Bit) {m : ℕ → ℤ} {σ : ℝ} (hσ : windowInner j < σ)
    (hm : Tendsto (fun n => (m n : ℝ) / r n) atTop (𝓝 σ)) (hb : σ ∉ badTimes w j b) :
    Tendsto (fun n => ((((X n (t n + directionSign b.forward * m n) b.coordinate -
        X n (t n) b.coordinate : ℤ) : ℝ) / P n : ℝ) : EReal)) atTop (𝓝 (value w j b σ)) := by
  have hc : ContinuousAt (fun v => w.windows j b.forward v b.coordinate)
      (Real.toNNReal (σ - windowInner j)) := by
    by_contra h
    exact hb ⟨hσ, h⟩
  set q : ℕ → ℤ := fun n => ⌊windowInner j * r n⌋
  have hq : Tendsto (fun n => (q n : ℝ) / r n) atTop (𝓝 (windowInner j)) :=
    floor_ratio _ hr
  set u : ℕ → ℝ≥0 := fun n => ((m n - q n).toNat : ℝ≥0) * Real.toNNReal (1 / r n)
  have hpos : ∀ᶠ n in atTop, 0 < r n ∧ q n ≤ m n := by
    filter_upwards [hr.eventually_gt_atTop 0, (hm.sub hq).eventually_const_lt
      (sub_pos.mpr hσ)] with n hn h
    refine ⟨hn, ?_⟩
    rw [← sub_div, div_pos_iff_of_pos_right hn] at h
    exact_mod_cast (sub_pos.mp h).le
  have hu : Tendsto u atTop (𝓝 (Real.toNNReal (σ - windowInner j))) := by
    refine ((continuous_real_toNNReal.tendsto _).comp (hm.sub hq)).congr' ?_
    filter_upwards [hpos] with n hn
    apply NNReal.eq
    have hz : (((m n - q n).toNat : ℕ) : ℝ) = m n - q n := by
      have : (((m n - q n).toNat : ℕ) : ℤ) = m n - q n := Int.toNat_of_nonneg (by linarith [hn.2])
      exact_mod_cast this
    have h1 : 0 ≤ (m n : ℝ) / r n - q n / r n := by
      rw [← sub_div]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn.2)) hn.1.le
    simp only [Function.comp_apply, u, NNReal.coe_mul, NNReal.coe_natCast, hz]
    rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ (by have := hn.1; positivity)]
    ring
  have h1 := eval_tendsto (windows_tendsto hw j b.forward) b.coordinate hu hc
  have h2 := offsets_tendsto hw j b.forward b.coordinate
  have h3 := (EReal.continuousAt_add (p := (w.offsets j b.forward b.coordinate,
    ((w.windows j b.forward (Real.toNNReal (σ - windowInner j)) b.coordinate : ℝ) : EReal)))
    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp
    (h2.prodMk_nhds ((continuous_coe_real_ereal.tendsto _).comp h1))
  refine h3.congr' ?_
  filter_upwards [hpos] with n hn
  have hz : (((m n - q n).toNat : ℕ) : ℤ) = m n - q n := Int.toNat_of_nonneg (by linarith [hn.2])
  simp only [Function.comp_apply, u]
  rw [window_at _ _ hn.1, hz]
  change ((((X n (t n + directionSign b.forward * q n) b.coordinate - X n (t n) b.coordinate : ℤ) :
    ℝ) / P n : ℝ) : EReal) + _ = _
  rw [← EReal.coe_add, ← add_div, ← Int.cast_add]
  have he : ⌊windowInner j * r n⌋ + (m n - q n) = m n := by simp only [q]; ring
  rw [he]
  congr 3
  simp only [q]
  ring

end CriticalFK.P1268
