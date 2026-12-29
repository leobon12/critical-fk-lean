import CriticalFK.P114Flow
import IGBlueprint.Lib.N38_3FinDet
import Mathlib.Topology.Order.T5
import IGBlueprint.Lib.ExtMillerWuShift
import InteractingSLE.Spec.Sec2.T2426Cert

/-! P114: swallowing times of the points of the positive half-line. `Str W a b`: the swallowing time
is strictly increasing on `(a, b)`, so no two points are swallowed at once. Deterministic. -/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P114
open QuantumZipper (H fwdHull fwdMap IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {W : ℝ → ℝ} {a b x y t ρ : ℝ}

theorem alv_alive (hW : Continuous W) (hW0 : W 0 = 0) (hy : 0 < y) :
    Alv W y t ↔ InteractingSLE.MartChar.RealFlow.Alive W y t :=
  InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hW (by rwa [hW0])

theorem alv_shift (hW : Continuous W) (hW0 : W 0 = 0) (hy : 0 < y) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (h : Alv W y ρ) :
    Alv W y (ρ + t) ↔ Alv (shiftDrive W ρ) (fwdMap W ρ y).re t := by
  have hS := QuantumZipper.RS.continuous_shiftDrive hW ρ
  have hS0 : shiftDrive W ρ 0 = 0 := by simp [shiftDrive]
  have hpos : 0 < (fwdMap W ρ y).re := by
    obtain ⟨v, hv⟩ := h
    exact InteractingSLE.re_fwdMap_pos hW hW0 hy hv ⟨hρ, le_rfl⟩
  have h' := h
  rw [alv_alive hW hW0 hy] at h'
  rw [alv_alive hW hW0 hy, alv_alive hS hS0 hpos, IGBlueprint.Lib.ExtMillerWu.alive_shift hW hS hρ ht h' fun s _ => rfl,
    InteractingSLE.Certify2426.re_fwdMap_eq_cflow hW (by rwa [hW0]) hρ h]

/-- On `(a, b)` the swallowing times are finite and strictly increasing. -/
def Str (W : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ q q', a < q → q < q' → q' < b → ∃ t, 0 ≤ t ∧ Alv W q' t ∧ ¬ Alv W q t

/-- `x` is swallowed at the time `ρ`, and nothing behind it. -/
def Lone (W : ℝ → ℝ) (x ρ : ℝ) : Prop := RealSwallowAt W x ρ ∧ ∀ y > x, Alv W y ρ

theorem Str.sub {a' b' : ℝ} (h : Str W a b) (ha : a ≤ a') (hb : b' ≤ b) : Str W a' b' :=
  fun q q' h1 h2 h3 => h q q' (ha.trans_lt h1) h2 (h3.trans_le hb)

/-- **Restart at a point which is swallowed alone.** -/
theorem Str.restart (hW : Continuous W) (hW0 : W 0 = 0) (hx : 0 < x) (hxb : x < b) (h : Str W x b) (hL : Lone W x ρ) :
    ∃ n : ℕ, Str (shiftDrive W ρ) 0 (1 / ((n : ℝ) + 1)) := by
  have hρ := hL.1.1.le
  set c : ℝ → ℝ := fun y => (fwdMap W ρ (y : ℂ)).re with hc
  have hmono : ∀ y y', x < y → y < y' → c y < c y' := fun y y' h1 h2 => by
    have := rl_lt hW hW0 false (hx.trans h1) h2 hρ (by simpa [sg] using hL.2 y h1)
    simpa [rl, sg] using this
  have hlip : ∀ y y', x < y → y < y' → c y' - c y ≤ y' - y := fun y y' h1 h2 =>
    gap_le hW hW0 hρ (hx.trans h1) h2 (hL.2 y h1) (hL.2 y' (h1.trans h2))
  have hcont : ContinuousOn c (Ioi x) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun y hy y' hy' => ?_).continuousOn
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases lt_trichotomy y y' with k | rfl | k
    · have h1 := hmono y y' hy k; have h2 := hlip y y' hy k
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h1), abs_sub_comm, abs_of_pos (sub_pos.2 k)]; exact h2
    · simp
    · have h1 := hmono y' y hy' k; have h2 := hlip y' y hy' k
      rw [abs_of_pos (sub_pos.2 h1), abs_of_pos (sub_pos.2 k)]; exact h2
  obtain ⟨b', hb1, hb2⟩ := exists_between hxb
  have hcb : 0 < c b' := by
    obtain ⟨v, hv⟩ := hL.2 b' hb1
    exact InteractingSLE.re_fwdMap_pos hW hW0 (hx.trans hb1) hv ⟨hρ, le_rfl⟩
  -- the image of `(x, b')` is `(0, c b')`
  have hsurj : ∀ q, 0 < q → q < c b' → ∃ y, x < y ∧ y < b' ∧ c y = q := fun q h1 h2 => by
    obtain ⟨y1, k1, -, k3⟩ := near_pos hW hW0 hx hL.1 h1
    have k4 : y1 < b' := by
      by_contra k
      rcases (not_lt.1 k).eq_or_lt with k | k
      · rw [k] at h2; exact lt_asymm h2 k3
      · exact lt_asymm (h2.trans (hmono b' y1 hb1 k)) k3
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc k4.le (hcont.mono fun z hz => k1.trans_le hz.1) ⟨le_of_lt k3, h2.le⟩
    exact ⟨y, k1.trans_le hy.1, lt_of_le_of_ne hy.2 fun k => by rw [k] at e; exact h2.ne e.symm, e⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hcb
  refine ⟨n, fun q q' h1 h2 h3 => ?_⟩
  obtain ⟨y, y1, y2, rfl⟩ := hsurj q h1 (h2.trans (h3.trans hn))
  obtain ⟨y', y1', y2', rfl⟩ := hsurj q' (h1.trans h2) (h3.trans hn)
  have hyy : y < y' := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · rw [k] at h2; exact lt_irrefl _ h2
    · exact lt_asymm h2 (hmono y' y y1' k)
  obtain ⟨t, ht, a1, a2⟩ := h y y' y1 hyy (y2'.trans hb2)
  have hρt : ρ ≤ t := by
    by_contra k
    exact a2 ((hL.2 y y1).le ht (not_le.1 k).le)
  refine ⟨t - ρ, sub_nonneg.2 hρt, ?_, fun k => a2 ?_⟩
  · rw [← alv_shift hW hW0 (hx.trans y1') hρ (sub_nonneg.2 hρt) (hL.2 y' y1'), add_sub_cancel]; exact a1
  · rw [← alv_shift hW hW0 (hx.trans y1) hρ (sub_nonneg.2 hρt) (hL.2 y y1), add_sub_cancel] at k; exact k

/-! ### The trace -/

section Trace
variable {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}

theorem lone_visit (hw : Continuous w) (hw0 : w 0 = 0) (h : InteractingSLE.IsGeneratingTrace w ⊤ η) {ρ : ℝ≥0} (hx : 0 < x)
    (hL : Lone (fun s => w s.toNNReal) x ρ) : η ρ = x := by
  have hW : Continuous fun s : ℝ => w s.toNNReal := hw.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simpa using hw0
  obtain ⟨s, hs, b, hb, e⟩ := IGBlueprint.Lib.N38_3Fin.dead_visit hw hw0 h hx (t := ρ) fun k =>
    hL.1.2.2 ((alv_alive hW hW0 hx).2 k)
  have h1 := (IGBlueprint.Lib.N38_3Fin.visit_dead hw hw0 h (hx.trans_le hb) e).2
  rw [← alv_alive hW hW0 (hx.trans_le hb)] at h1
  rcases hb.eq_or_lt with rfl | hb
  · have : ρ ≤ s := by
      by_contra k
      exact h1 (hL.1.2.1 s ⟨s.coe_nonneg, by exact_mod_cast not_le.1 k⟩)
    rw [le_antisymm this hs, e]
  · exact absurd ((hL.2 b hb).le s.coe_nonneg (by exact_mod_cast hs)) h1

/-- **All points but countably many of an interval with strictly increasing swallowing times are
swallowed at times of `Z`**, if the trace is injective off `Z`. -/
theorem Str.lone (hw : Continuous w) (hw0 : w 0 = 0) (h : InteractingSLE.IsGeneratingTrace w ⊤ η) {Z : Set ℝ≥0}
    (hZ : IsClosed Z) (hinj : ∀ s t : ℝ≥0, s < t → (∀ u ∈ Icc s t, u ∉ Z) → InjOn η (Icc s t))
    (ha : 0 ≤ a) (hS : Str (fun s => w s.toNNReal) a b) :
    {x ∈ Ioo a b | ¬ ∃ ρ : ℝ≥0, ρ ∈ Z ∧ Lone (fun s => w s.toNNReal) x ρ}.Countable := by
  have hW : Continuous fun s : ℝ => w s.toNNReal := hw.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simpa using hw0
  have key : ∀ x ∈ Ioo a b, ∃ ρ : ℝ≥0, Lone (fun s => w s.toNNReal) x ρ := fun x hx => by
    have hx0 := ha.trans_lt hx.1
    obtain ⟨q, h1, h2⟩ := exists_between hx.2
    obtain ⟨t, ht, -, h3⟩ := hS x q hx.1 h1 h2
    obtain ⟨σ, hσ, h4⟩ := InteractingSLE.exists_realSwallowAt hW hW0 hx0 ht h3
    refine ⟨⟨σ, hσ.1.le⟩, h4, fun y hy => ?_⟩
    obtain ⟨q, h1, h2⟩ := exists_between (lt_min hy hx.2)
    obtain ⟨t, ht, h5, h3⟩ := hS x q hx.1 h1 (h2.trans_le (min_le_right _ _))
    refine alv_mono_pos hW hW0 h4.1.le (hx0.trans h1) (h2.trans_le (min_le_left _ _)).le (h5.le h4.1.le ?_)
    by_contra k
    exact h3 (h4.2.1 t ⟨ht, not_le.1 k⟩)
  choose! T hT using key
  have hmono : StrictMonoOn T (Ioo a b) := fun x hx y hy hxy => by
    by_contra k
    exact (hT y hy).1.2.2 (((hT x hx).2 y hxy).le (T y).coe_nonneg (by exact_mod_cast not_lt.1 k))
  refine (hmono.monotoneOn.countable_not_continuousWithinAt).mono ?_
  rintro x ⟨hx, hno⟩
  refine ⟨hx, fun hcx => hno ⟨T x, ?_, hT x hx⟩⟩
  by_contra hxZ
  -- a time interval off `Z`
  have hcx' : ContinuousAt T x := hcx.continuousAt (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨V, hV, hVc, hVZ⟩ : ∃ V ∈ 𝓝 (T x), OrdConnected V ∧ V ⊆ Zᶜ :=
    ⟨ordConnectedComponent Zᶜ (T x), ordConnectedComponent_mem_nhds.2 (hZ.isOpen_compl.mem_nhds hxZ),
      inferInstance, ordConnectedComponent_subset⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hcx' hV) (Ioo_mem_nhds hx.1 hx.2))
  obtain ⟨x₁, e1⟩ : ∃ x₁, x₁ = x - ε / 2 := ⟨_, rfl⟩
  obtain ⟨x₂, e2⟩ : ∃ x₂, x₂ = x + ε / 2 := ⟨_, rfl⟩
  have hJ : Icc x₁ x₂ ⊆ T ⁻¹' V ∩ Ioo a b := fun z hz => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  have h12 : x₁ < x₂ := by linarith
  have m1 : x₁ ∈ Icc x₁ x₂ := ⟨le_rfl, h12.le⟩
  have m2 : x₂ ∈ Icc x₁ x₂ := ⟨h12.le, le_rfl⟩
  have hst : T x₁ < T x₂ := hmono (hJ m1).2 (hJ m2).2 h12
  have hI := hinj _ _ hst fun u hu => hVZ (hVc.out (hJ m1).1 (hJ m2).1 hu)
  have hηc := IGBlueprint.Lib.N38_3Fin.gen_cont h
  have hvis : ∀ z ∈ Icc x₁ x₂, η (T z) = z := fun z hz => lone_visit hw hw0 h (ha.trans_lt (hJ hz).2.1) (hT z (hJ hz).2)
  have hmaps : ∀ z ∈ Icc x₁ x₂, T z ∈ Icc (T x₁) (T x₂) := fun z hz =>
    ⟨hmono.monotoneOn (hJ m1).2 (hJ hz).2 hz.1, hmono.monotoneOn (hJ hz).2 (hJ m2).2 hz.2⟩
  have hTc : ContinuousOn T (Icc x₁ x₂) := by
    have he : IsClosedEmbedding ((Icc (T x₁) (T x₂)).restrict η) :=
      (hηc.continuousOn.restrict).isClosedEmbedding (injOn_iff_injective.1 hI)
    let T' : Icc x₁ x₂ → Icc (T x₁) (T x₂) := fun z => ⟨T z, hmaps z z.2⟩
    have h1 : Continuous T' := by
      refine he.isEmbedding.continuous_iff.2 ?_
      have : (Icc (T x₁) (T x₂)).restrict η ∘ T' = fun z : Icc x₁ x₂ => ((z : ℝ) : ℂ) := funext fun z => hvis z z.2
      rw [this]; fun_prop
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp h1)
  obtain ⟨u, hu, him⟩ := IGBlueprint.Lib.N38_3Fin.off_real hw hw0 h hst
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc h12.le hTc ⟨hu.1.le, hu.2.le⟩
  rw [← e, hvis z hz, Complex.ofReal_im] at him
  exact lt_irrefl _ him

end Trace

end CriticalFK.P114
