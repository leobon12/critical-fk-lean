import CriticalFK.P576Shift
import CriticalFK.P576Stop
import CriticalFK.P576Inf
import Mathlib.MeasureTheory.Measure.Support

/-! Almost every point of a joint limit is a limit of actual readings; what this says about
the record of one run. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-! ### Points of the support -/

lemma exists_sample_filter {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {P : ℕ → Measure Ω} {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : Measure X}
    (h : S03.WeakLimit (fun n => (P n).map (f n)) ν) (hν : IsProbabilityMeasure ν)
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (P n)) {G : ℕ → Set Ω}
    (hG : ∀ᶠ n in atTop, P n (G n)ᶜ = 0) :
    ∀ᵐ w ∂ν, ∃ L : Filter (ℕ × Ω), L.NeBot ∧ Tendsto Prod.fst L atTop ∧
      Tendsto (fun q => f q.1 q.2) L (𝓝 w) ∧ ∀ᶠ q in L, q.2 ∈ G q.1 := by
  filter_upwards [Measure.support_mem_ae (μ := ν)] with w hw
  refine ⟨(comap Prod.fst atTop ⊓ comap (fun q => f q.1 q.2) (𝓝 w)) ⊓ 𝓟 {q | q.2 ∈ G q.1},
    ?_, tendsto_comap.mono_left (inf_le_left.trans inf_le_left),
    tendsto_comap.mono_left (inf_le_left.trans inf_le_right),
    mem_inf_of_right (mem_principal_self _)⟩
  rw [inf_principal_neBot_iff]
  intro S hS
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_inf_iff_superset.mp hS
  obtain ⟨A',hA',hAA⟩ := mem_comap.mp hA
  obtain ⟨B',hB',hBB⟩ := mem_comap.mp hB
  obtain ⟨O,hOB,hO,hwO⟩ := mem_nhds_iff.mp hB'
  have hpos : 0 < ν O := Measure.mem_support_iff_forall w |>.mp hw O (hO.mem_nhds hwO)
  have hpm : ∀ᶠ n in atTop, IsProbabilityMeasure ((P n).map (f n)) := hp.mono fun n hn =>
    (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 hn
  have hlim := hpos.trans_le (weak_open_le h hν hpm hO)
  obtain ⟨n,h1,h2,h3⟩ := ((eventually_lt_of_lt_liminf hlim).and (hG.and hA')).exists
  rw [Measure.map_apply (hf n) hO.measurableSet] at h1
  have h4 : (f n ⁻¹' O ∩ G n).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have h5 : f n ⁻¹' O ⊆ (G n)ᶜ := fun x hx hxG => (hc ▸ ⟨hx,hxG⟩ : x ∈ (∅ : Set Ω))
    exact h1.ne' (measure_mono_null h5 h2)
  obtain ⟨x,hx,hxG⟩ := h4
  exact ⟨(n,x),hAB ⟨hAA h3,hBB (hOB hx)⟩,hxG⟩

/-! ### Limits of the records of raw letters -/

/-- The path of the letters `x`, constant at negative times. -/
def letterPath (x : ℕ → RawMove) : S20.IntegerPath := fun t a => walk x t.toNat a

lemma path_bounded {Q : Type*} {L : Filter Q} {z : Q → VectorPath} {y : VectorPath}
    (h : Tendsto z L (𝓝 y)) (K : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in L, ∀ t ≤ K, ‖z q t‖ ≤ B := by
  obtain ⟨B,hB0,hB⟩ := GMCTilings.CadlagPath.exists_bound y (K+1)
  refine ⟨B+1,by linarith,?_⟩
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h 1 one_pos (K+1)]
    with q ⟨l,hl1,hl2⟩ t ht
  have h1 : l (l.symm t) = t := l.apply_symm_apply t
  have h2 : l.symm t ≤ K+1 := by
    have h3 := (abs_le.mp (hl1 (l.symm t))).1
    rw [h1] at h3
    have h4 : (t:ℝ) ≤ K := by exact_mod_cast ht
    have : ((l.symm t : ℝ≥0) : ℝ) ≤ ((K+1 : ℝ≥0) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h5 := hl2 _ h2
  rw [h1, dist_eq_norm] at h5
  have h6 := hB _ h2
  have h7 := norm_sub_norm_le (z q t) (y (l.symm t))
  linarith

lemma letter_window (x : ℕ → RawMove) {r : ℝ} (hr : 0 ≤ r) (P : ℝ) (j : ℕ) :
    (S20.observeTangent (letterPath x) 0 r P).windows j true = win r P (lowAt j r) x := by
  have hw : 0 ≤ S20.windowInner j * r := by unfold S20.windowInner; positivity
  have hfl : ⌊S20.windowInner j * r⌋ = (lowAt j r : ℤ) := (Int.natCast_floor_eq_floor hw).symm
  simp only [S20.observeTangent, win, S20.directionSign, ite_true, one_mul, zero_add, hfl,
    letterPath]
  rfl

/-- The oscillation bounds the positions in the central window. -/
lemma osc_position (x : ℕ → RawMove) {r P : ℝ} (hP : 0 < P) (j v : ℕ)
    (hv : (v : ℝ) ≤ S20.windowInner j * r + 1 ∧ (v:ℤ) ≤ ⌈S20.windowInner j * r⌉) (a : Fin 2) :
    ENNReal.ofReal (|(walk x v a : ℝ)| / P) ≤
      (S20.observeTangent (letterPath x) 0 r P).oscillation j := by
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hP.le)
  have h1 : (walk x v a).natAbs ≤ ((Finset.Icc (-⌈S20.windowInner j * r⌉)
      ⌈S20.windowInner j * r⌉).sup fun k => (Finset.univ : Finset (Fin 2)).sup fun a =>
        (letterPath x (0 + k) a - letterPath x 0 a).natAbs) := by
    refine le_trans ?_ (Finset.le_sup (f := fun k : ℤ => (Finset.univ : Finset (Fin 2)).sup
      fun a => (letterPath x (0 + k) a - letterPath x 0 a).natAbs)
      (Finset.mem_Icc.mpr ⟨by omega,hv.2⟩ : (v:ℤ) ∈ _))
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun a => (letterPath x (0 + (v:ℤ)) a -
      letterPath x 0 a).natAbs) (Finset.mem_univ a))
    simp [letterPath, walk]
  calc |(walk x v a : ℝ)| = ((walk x v a).natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := by exact_mod_cast h1

/-- Positions up to a fixed time at every place of a window. -/
lemma win_position (x : ℕ → RawMove) {r P : ℝ} (hr : 0 < r) (hP : 0 < P) (st v : ℕ) (a : Fin 2) :
    |((walk x (st+v) a - walk x st a : ℤ) : ℝ)| / P ≤
      ‖win r P st x (Real.toNNReal ((v + 1/2)/r))‖ := by
  have h0 : 0 < Real.toNNReal (1/r) := Real.toNNReal_pos.mpr (by positivity)
  have hfl : ⌊Real.toNNReal ((v + 1/2)/r) / Real.toNNReal (1/r)⌋₊ = v := by
    rw [← Real.toNNReal_div (by positivity)]
    have : ((v:ℝ) + 1/2)/r / (1/r) = v + 1/2 := by field_simp
    have hc : ((Real.toNNReal ((v:ℝ)+1/2) : ℝ≥0) : ℝ) = v + 1/2 :=
      Real.coe_toNNReal _ (by positivity)
    rw [this, Nat.floor_eq_iff zero_le]
    constructor
    · rw [← NNReal.coe_le_coe, hc]; push_cast; linarith
    · rw [← NNReal.coe_lt_coe, hc]; push_cast; linarith
  have he : win r P st x (Real.toNNReal ((v + 1/2)/r)) = WithLp.toLp 2 fun a : Fin 2 =>
      ((walk x (st+v) a - walk x st a : ℤ) : ℝ) / P := by
    have : win r P st x (Real.toNNReal ((v + 1/2)/r)) = WithLp.toLp 2 fun a : Fin 2 =>
        ((walk x (st+⌊Real.toNNReal ((v + 1/2)/r) / Real.toNNReal (1/r)⌋₊) a -
          walk x st a : ℤ) : ℝ) / P := by
      simp only [win, GMCTilings.stepPath, h0, dite_true]
      rfl
    rw [this, hfl]
  rw [he]
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ a)
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hP]

section limits
variable {Q : Type*} {L : Filter Q} {r : Q → ℝ} {x : Q → ℕ → RawMove}
  {ρ : S20.TangentRecord}

lemma perAt_pos {r : ℝ} (hr : 100 ≤ r) : 0 < perAt r := by
  have : 0 < Real.log r := Real.log_pos (by linarith)
  unfold perAt; positivity

/-- A finite oscillation at one scale bounds the walk at all larger times. -/
lemma walk_bounded (hr : Tendsto r L atTop)
    (h : Tendsto (fun q => S20.observeTangent (letterPath (x q)) 0 (r q) (perAt (r q))) L (𝓝 ρ))
    {j : ℕ} (hj : ρ.oscillation j < ∞) (K : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ q in L, ∀ v : ℕ, (v:ℝ) ≤ K * r q → ∀ a, |(walk (x q) v a : ℝ)| ≤ B * perAt (r q) := by
  obtain ⟨M,hM1,hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hj
  have hosc := ((continuous_oscillation j).tendsto ρ).comp h
  have hwin := ((continuous_window j true).tendsto ρ).comp h
  obtain ⟨B,hB0,hB⟩ := path_bounded hwin (Real.toNNReal (K+1))
  refine ⟨M+B,by positivity,?_⟩
  filter_upwards [hosc.eventually (gt_mem_nhds hM1), hB, hr.eventually_ge_atTop 100]
    with q h1 h2 h3 v hv a
  have hr0 : 0 < r q := by linarith
  have hP := perAt_pos h3
  have hwi : 0 ≤ S20.windowInner j * r q := by unfold S20.windowInner; positivity
  have hsmall : ∀ v : ℕ, (v:ℤ) ≤ ⌈S20.windowInner j * r q⌉ →
      |(walk (x q) v a : ℝ)| ≤ M * perAt (r q) := by
    intro v hv
    have h4 : (v:ℝ) ≤ S20.windowInner j * r q + 1 := by
      have h5 : (v:ℝ) ≤ (⌈S20.windowInner j * r q⌉ : ℤ) := by exact_mod_cast hv
      linarith [Int.ceil_lt_add_one (S20.windowInner j * r q)]
    have h5 := (osc_position (x q) hP j v ⟨h4,hv⟩ a).trans h1.le
    rw [← ENNReal.ofReal_coe_nnreal] at h5
    exact (div_le_iff₀ hP).mp ((ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg M)).mp h5)
  by_cases hc : (v:ℤ) ≤ ⌈S20.windowInner j * r q⌉
  · refine (hsmall v hc).trans (mul_le_mul_of_nonneg_right (by linarith) hP.le)
  · have hlow : lowAt j (r q) ≤ v := by
      have h4 : ((lowAt j (r q) : ℕ) : ℝ) ≤ S20.windowInner j * r q := Nat.floor_le hwi
      have h5 : ((lowAt j (r q) : ℕ) : ℝ) ≤ (⌈S20.windowInner j * r q⌉ : ℤ) :=
        h4.trans (Int.le_ceil _)
      have h6 : ((lowAt j (r q) : ℕ) : ℤ) ≤ ⌈S20.windowInner j * r q⌉ := by exact_mod_cast h5
      omega
    have h4 := hsmall (lowAt j (r q)) (by
      have h4 : ((lowAt j (r q) : ℕ) : ℝ) ≤ S20.windowInner j * r q := Nat.floor_le hwi
      exact_mod_cast h4.trans (Int.le_ceil _))
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hlow
    have h5 := win_position (x q) hr0 hP (lowAt j (r q)) u a
    have h6 := h2 (Real.toNNReal ((u + 1/2)/r q)) (Real.toNNReal_le_toNNReal (by
      rw [div_le_iff₀ hr0]; push_cast at hv
      have : (0:ℝ) ≤ lowAt j (r q) := Nat.cast_nonneg _
      nlinarith))
    have h6' : ‖win (r q) (perAt (r q)) (lowAt j (r q)) (x q)
        (Real.toNNReal ((u + 1/2)/r q))‖ ≤ B := by
      rw [← letter_window (x q) hr0.le]; exact h6
    have h7 := (div_le_iff₀ hP).mp (h5.trans h6')
    push_cast at h7
    have h8 := abs_sub_abs_le_abs_sub (walk (x q) (lowAt j (r q) + u) a : ℝ)
      (walk (x q) (lowAt j (r q)) a : ℝ)
    rw [add_mul]; linarith

lemma osc_anti (X : S20.IntegerPath) (t : ℤ) {r P : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) :
    Antitone (S20.observeTangent X t r P).oscillation := by
  intro i j hij
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Finset.sup_mono ?_)) hP)
  have h1 : S20.windowInner j * r ≤ S20.windowInner i * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr
    unfold S20.windowInner
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have h2 := Int.ceil_le_ceil h1
  exact Finset.Icc_subset_Icc (neg_le_neg h2) h2

lemma limit_anti [L.NeBot] (hr : Tendsto r L atTop)
    (h : Tendsto (fun q => S20.observeTangent (letterPath (x q)) 0 (r q) (perAt (r q))) L (𝓝 ρ)) :
    Antitone ρ.oscillation := by
  intro i j hij
  refine le_of_tendsto_of_tendsto (((continuous_oscillation j).tendsto ρ).comp h)
    (((continuous_oscillation i).tendsto ρ).comp h) ?_
  filter_upwards [hr.eventually_ge_atTop 100] with q hq
  exact osc_anti _ _ (by linarith) (perAt_pos hq).le hij

lemma limit_finite [L.NeBot] (hr : Tendsto r L atTop)
    (h : Tendsto (fun q => S20.observeTangent (letterPath (x q)) 0 (r q) (perAt (r q))) L (𝓝 ρ))
    (hj : ∃ j, ρ.oscillation j < ∞) : ∀ i, ρ.oscillation i < ∞ := by
  obtain ⟨j,hj⟩ := hj
  obtain ⟨B,hB0,hB⟩ := walk_bounded hr h hj 2
  intro i
  refine lt_of_le_of_lt ((limit_anti hr h) (Nat.zero_le i)) (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := B)))
  refine le_of_tendsto (((continuous_oscillation 0).tendsto ρ).comp h) ?_
  filter_upwards [hB, hr.eventually_ge_atTop 100] with q h1 h2
  have hP := perAt_pos h2
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hP).mpr ?_)
  have hsup : ((Finset.Icc (-⌈S20.windowInner 0 * r q⌉) ⌈S20.windowInner 0 * r q⌉).sup fun k =>
      (Finset.univ : Finset (Fin 2)).sup fun a =>
        (letterPath (x q) (0 + k) a - letterPath (x q) 0 a).natAbs) ≤ ⌊B * perAt (r q)⌋₊ := by
    refine Finset.sup_le fun k hk => Finset.sup_le fun a _ => Nat.le_floor ?_
    have hk2 := (Finset.mem_Icc.mp hk).2
    have h3 : ((k.toNat : ℕ) : ℝ) ≤ 2 * r q := by
      have h4 : (k.toNat : ℤ) ≤ ⌈S20.windowInner 0 * r q⌉ := by
        have : 0 ≤ ⌈S20.windowInner 0 * r q⌉ := Int.ceil_nonneg (by
          unfold S20.windowInner; positivity)
        omega
      have h5 : ((k.toNat : ℕ) : ℝ) ≤ (⌈S20.windowInner 0 * r q⌉ : ℤ) := by exact_mod_cast h4
      have h6 := Int.ceil_lt_add_one (S20.windowInner 0 * r q)
      have h7 : S20.windowInner 0 * r q = r q := by simp [S20.windowInner]
      linarith
    have h4 := h1 _ h3 a
    have h5 : letterPath (x q) (0 + k) a - letterPath (x q) 0 a = walk (x q) k.toNat a := by
      simp [letterPath, walk]
    rw [h5, Nat.cast_natAbs, Int.cast_abs]
    exact h4
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))

lemma limit_offsets [L.NeBot] (hr : Tendsto r L atTop)
    (h : Tendsto (fun q => S20.observeTangent (letterPath (x q)) 0 (r q) (perAt (r q))) L (𝓝 ρ))
    (hj : ∃ j, ρ.oscillation j < ∞) : ∃ B : ℝ, ∀ (j : ℕ) (b : Bool) (a : Fin 2),
      ((-B : ℝ) : EReal) ≤ ρ.offsets j b a ∧ ρ.offsets j b a ≤ (B : EReal) := by
  obtain ⟨j₀,hj⟩ := hj
  obtain ⟨B,hB0,hB⟩ := walk_bounded hr h hj 1
  refine ⟨B,fun j b a => ?_⟩
  have ht := ((continuous_offset j b a).tendsto ρ).comp h
  have hev : ∀ᶠ q in L, |(((letterPath (x q) (0 + S20.directionSign b *
      ⌊S20.windowInner j * r q⌋) a - letterPath (x q) 0 a : ℤ) : ℝ) / perAt (r q))| ≤ B := by
    filter_upwards [hB, hr.eventually_ge_atTop 100] with q h1 h2
    have hP := perAt_pos h2
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    have h5 : letterPath (x q) (0 + S20.directionSign b * ⌊S20.windowInner j * r q⌋) a -
        letterPath (x q) 0 a =
        walk (x q) (S20.directionSign b * ⌊S20.windowInner j * r q⌋).toNat a := by
      simp [letterPath, walk]
    rw [h5]
    refine h1 _ ?_ a
    have hw : S20.windowInner j ≤ 1 := by
      unfold S20.windowInner
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hw0 : 0 ≤ S20.windowInner j * r q := by unfold S20.windowInner; positivity
    have h6 : 0 ≤ ⌊S20.windowInner j * r q⌋ := Int.floor_nonneg.mpr hw0
    have h7 : (S20.directionSign b * ⌊S20.windowInner j * r q⌋).toNat ≤
        ⌊S20.windowInner j * r q⌋.toNat := by
      cases b <;> simp [S20.directionSign, h6]
    have h8 : ((⌊S20.windowInner j * r q⌋.toNat : ℕ) : ℝ) ≤ S20.windowInner j * r q := by
      have : ((⌊S20.windowInner j * r q⌋.toNat : ℕ) : ℤ) = ⌊S20.windowInner j * r q⌋ :=
        Int.toNat_of_nonneg h6
      calc _ = ((⌊S20.windowInner j * r q⌋ : ℤ) : ℝ) := by exact_mod_cast this
        _ ≤ _ := Int.floor_le _
    have h9 : (((S20.directionSign b * ⌊S20.windowInner j * r q⌋).toNat : ℕ) : ℝ) ≤
        ((⌊S20.windowInner j * r q⌋.toNat : ℕ) : ℝ) := by exact_mod_cast h7
    nlinarith
  constructor
  · refine ge_of_tendsto ht (hev.mono fun q hq => ?_)
    exact EReal.coe_le_coe_iff.mpr (abs_le.mp hq).1
  · refine le_of_tendsto ht (hev.mono fun q hq => ?_)
    exact EReal.coe_le_coe_iff.mpr (abs_le.mp hq).2

end limits

end CriticalFK.P576
