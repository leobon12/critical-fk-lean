import CriticalFK.P935Seq
import CriticalFK.P935Mass

/-! P935 (6): from one coupling for each accuracy (`Step`) to `Coupling`: errors `2^{-j}`, Borel–Cantelli, areas in a compact window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

/-- What is known about a pair of a sphere and a disk. -/
def Close (K δ : ℝ) (p : Ball × Core) : Prop :=
  (∃ c, Seen K c p.2 p.1) ∧ mass 2 p.1.1 ≤ mass 2 p.2.1 + ENNReal.ofReal δ ∧ mass 2 p.2.1 ≤ mass 2 p.1.1 + ENNReal.ofReal δ

/-- One coupling of the sphere with a disk of small perimeter. -/
def Step : Prop := ∀ K a δ ε : ℝ, 0 < K → a ∈ Ioo (0 : ℝ) 1 → 0 < δ → 0 < ε → ∃ K' ≥ K, ∃ l₀ > (0 : ℝ), ∀ l ∈ Ioo 0 l₀, ∃ P : Measure (Ball × Core),
  IsFiniteMeasure P ∧ P.map Prod.fst ≤ ballLaw ∧ P.map Prod.snd ≤ diskLaw l ∧ (∀ᵐ p ∂P, Close K' δ p) ∧
  ∀ E ⊆ {y : Ball | mass 2 y.1 ∈ areaWin a}, MeasurableSet E → ballLaw E ≤ P (Prod.fst ⁻¹' E) + ENNReal.ofReal ε

/-- The errors. -/
def err (j : ℕ) : ℝ := (1 / 2) ^ (j + 1)
theorem err_pos (j : ℕ) : 0 < err j := by unfold err; positivity
theorem err_lt (j : ℕ) : err j < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by simp)
theorem err_anti {i j : ℕ} (h : i ≤ j) : err j ≤ err i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
theorem err_tendsto : Tendsto err atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
theorem err_sum (n : ℕ) : ∑' i, ENNReal.ofReal (err (n + i)) ≠ ⊤ := by
  have hs : Summable fun i => err (n + i) := by
    have : Summable err := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    simpa only [add_comm] using (summable_nat_add_iff n).2 this
  exact hs.tsum_ofReal_ne_top

theorem win_anti {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : areaWin a ⊆ areaWin b :=
  Icc_subset_Icc (ENNReal.ofReal_le_ofReal h) (ENNReal.ofReal_le_ofReal (inv_anti₀ hb h))

theorem win_exists {x : ℝ≥0∞} (h0 : 0 < x) (h1 : x < ⊤) : ∃ n, x ∈ areaWin (err n) := by
  have hx := ENNReal.toReal_pos h0.ne' h1.ne
  have ht : 0 < min x.toReal x.toReal⁻¹ := lt_min hx (inv_pos.2 hx)
  obtain ⟨n, hn⟩ := (err_tendsto.eventually (gt_mem_nhds ht)).exists
  refine ⟨n, (win_iff (err_pos n) x).2 ⟨(hn.trans_le (min_le_left _ _)).le, ?_⟩⟩
  have := inv_anti₀ (err_pos n) (hn.trans_le (min_le_right _ _)).le
  rwa [inv_inv] at this

/-- Areas which differ by at most `e` stay in the window. -/
theorem win_move {a e : ℝ} (ha : 0 < a) (he : 0 < e) {x y : ℝ≥0∞} (h1 : y ≤ x + ENNReal.ofReal e) (h2 : x ≤ y + ENNReal.ofReal e)
    (hy : y.toReal ∈ Icc (a + e) (a⁻¹ - e)) : x ∈ areaWin a := by
  have hy' : y ≠ ⊤ := by
    rintro rfl
    have := hy.1; simp only [ENNReal.toReal_top] at this; linarith
  constructor
  · have h3 : ENNReal.ofReal a + ENNReal.ofReal e ≤ x + ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add ha.le he.le]
      exact ((ENNReal.ofReal_le_iff_le_toReal hy').2 hy.1).trans h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  · have h0 : 0 ≤ a⁻¹ - e := ENNReal.toReal_nonneg.trans hy.2
    calc x ≤ y + ENNReal.ofReal e := h2
      _ ≤ ENNReal.ofReal (a⁻¹ - e) + ENNReal.ofReal e := by gcongr; exact (ENNReal.le_ofReal_iff_toReal_le hy' h0).2 hy.2
      _ = ENNReal.ofReal a⁻¹ := by rw [← ENNReal.ofReal_add h0 he.le, sub_add_cancel]

/-- **All couplings on one space**, abstract form: `u` is the area below, `v` the area above. -/
theorem sequence {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X] (B : Measure Y) [SigmaFinite B]
    (P : ℕ → Measure (Y × X)) [hfin : ∀ j, IsFiniteMeasure (P j)] (h1 : ∀ j, (P j).map Prod.fst ≤ B) {u : Y → ℝ≥0∞} (hu : Measurable u)
    {N : Set X} (hN : MeasurableSet N) (x₀ : X) (h0 : x₀ ∈ N) (hP : ∀ j, P j (Prod.snd ⁻¹' N) = 0) {C : ℕ → Y × X → Prop} (h3 : ∀ j, ∀ᵐ p ∂P j, C j p)
    (hpos : ∀ᵐ y ∂B, 0 < u y ∧ u y < ⊤)
    (h4 : ∀ j, ∀ E ⊆ {y | u y ∈ areaWin (err j)}, MeasurableSet E → B E ≤ P j (Prod.fst ⁻¹' E) + ENNReal.ofReal (err j)) :
    ∃ (κ : Kernel Y (ℕ → X)) (S : ℕ → Set (Y × (ℕ → X))), IsMarkovKernel κ ∧ (∀ j, MeasurableSet (S j)) ∧
      (∀ j, ((B ⊗ₘ κ).restrict (S j)).map (fun ω => ω.2 j) = (P j).map Prod.snd) ∧
      (∀ᵐ ω ∂B ⊗ₘ κ, ∀ j, ω ∈ S j → C j (ω.1, ω.2 j)) ∧ (∀ᵐ ω ∂B ⊗ₘ κ, 0 < u ω.1 ∧ u ω.1 < ⊤) ∧ (∀ᵐ ω ∂B ⊗ₘ κ, ∀ᶠ j in atTop, ω ∈ S j) ∧
      ∀ j (A : Set (Y × X)), MeasurableSet A → (B ⊗ₘ κ) {ω | ω ∈ S j ∧ (ω.1, ω.2 j) ∈ A} = P j A := by
  obtain ⟨κ, hκ, hκP⟩ := all_kernels B P h1 x₀ hN h0 hP
  have m0 : ∀ j, Measurable fun ω : Y × (ℕ → X) => ω.2 j := fun j => (measurable_pi_apply j).comp measurable_snd
  have m1 : ∀ j, Measurable fun ω : Y × (ℕ → X) => (ω.1, ω.2 j) := fun j => measurable_fst.prodMk (m0 j)
  let S : ℕ → Set (Y × (ℕ → X)) := fun j => {ω | ω.2 j ∉ N}
  have mS : ∀ j, MeasurableSet (S j) := fun j => m0 j hN.compl
  have hval : ∀ j (A : Set (Y × X)), MeasurableSet A → (B ⊗ₘ κ) {ω | ω ∈ S j ∧ (ω.1, ω.2 j) ∈ A} = P j A := fun j A hA => by
    rw [← hκP j, Measure.map_apply (m1 j) hA, Measure.restrict_apply (m1 j hA), inter_comm]; rfl
  have hfst : (B ⊗ₘ κ).map Prod.fst = B := Measure.fst_compProd _ _
  have hp : ∀ᵐ ω ∂B ⊗ₘ κ, 0 < u ω.1 ∧ u ω.1 < ⊤ := by
    rw [← hfst] at hpos
    exact ae_of_ae_map measurable_fst.aemeasurable hpos
  refine ⟨κ, S, hκ, mS, fun j => ?_, ?_, hp, ?_, hval⟩
  · rw [← hκP j, Measure.map_map measurable_snd (m1 j)]; rfl
  · refine ae_all_iff.2 fun j => (ae_restrict_iff' (mS j)).1 ?_
    have := h3 j
    rw [← hκP j] at this
    exact ae_of_ae_map (m1 j).aemeasurable this
  · have key : ∀ n, ∀ᵐ ω ∂B ⊗ₘ κ, u ω.1 ∈ areaWin (err n) → ∀ᶠ j in atTop, ω ∈ S j := fun n => by
      let W : Set Y := {y | u y ∈ areaWin (err n)}
      have mW : MeasurableSet W := hu measurableSet_Icc
      have hle : ∀ i, (B ⊗ₘ κ) {ω | ω.1 ∈ W ∧ ω ∉ S (n + i)} ≤ ENNReal.ofReal (err (n + i)) := fun i => by
        have e0 : (B ⊗ₘ κ) (Prod.fst ⁻¹' W) = B W := by rw [← Measure.map_apply measurable_fst mW, hfst]
        have e1 := h4 (n + i) W (fun y hy => win_anti (err_pos _) (err_anti (Nat.le_add_right n i)) hy) mW
        have e2 := hval (n + i) (Prod.fst ⁻¹' W) (measurable_fst mW)
        have e3 := measure_inter_add_sdiff (μ := B ⊗ₘ κ) (Prod.fst ⁻¹' W) (mS (n + i))
        have e4 : (Prod.fst ⁻¹' W ∩ S (n + i) : Set (Y × (ℕ → X))) = {ω | ω ∈ S (n + i) ∧ (ω.1, ω.2 (n + i)) ∈ (Prod.fst ⁻¹' W : Set (Y × X))} := by
          rw [inter_comm]; rfl
        rw [e4, e2, e0] at e3
        exact (ENNReal.add_le_add_iff_left (measure_ne_top (P (n + i)) _)).1 (e3.le.trans e1)
      have hbc := ae_eventually_notMem (μ := B ⊗ₘ κ) (s := fun i => {ω | ω.1 ∈ W ∧ ω ∉ S (n + i)})
        ((ENNReal.tsum_le_tsum hle).trans_lt (err_sum n).lt_top).ne
      filter_upwards [hbc] with ω hω hW
      obtain ⟨i₀, hi⟩ := eventually_atTop.1 hω
      refine eventually_atTop.2 ⟨n + i₀, fun j hj => ?_⟩
      have := hi (j - n) (by omega)
      rw [show n + (j - n) = j by omega] at this
      by_contra hn
      exact this ⟨hW, hn⟩
    filter_upwards [ae_all_iff.2 key, hp] with ω hω hp
    obtain ⟨n, hn⟩ := win_exists hp.1 hp.2
    exact hω n hn

theorem err_ennreal : Tendsto (fun j => ENNReal.ofReal (err j)) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal err_tendsto

/-- Areas converge. -/
theorem area_tendsto {x : ℕ → ℝ≥0∞} {y : ℝ≥0∞} (hy : y < ⊤)
    (h : ∀ᶠ j in atTop, y ≤ x j + ENNReal.ofReal (err j) ∧ x j ≤ y + ENNReal.ofReal (err j)) : Tendsto x atTop (𝓝 y) := by
  have b1 : Tendsto (fun j => y - ENNReal.ofReal (err j)) atTop (𝓝 y) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := y) (f := atTop (α := ℕ))) err_ennreal (Or.inl hy.ne)
    rwa [tsub_zero] at this
  have b2 : Tendsto (fun j => y + ENNReal.ofReal (err j)) atTop (𝓝 y) := by
    have := (tendsto_const_nhds (x := y) (f := atTop (α := ℕ))).add err_ennreal
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' b1 b2 (h.mono fun j hj => tsub_le_iff_right.2 hj.1) (h.mono fun j hj => hj.2)

/-- The coupled disks have nearly the whole mass of the sphere in an area window. -/
theorem loss {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {B : Measure Y} {P : Measure (Y × X)} {u : Y → ℝ≥0∞} {v : X → ℝ≥0∞} (hu : Measurable u)
    (hB : ∀ I : Set ℝ, MeasurableSet I → B {y | (u y).toReal ∈ I} = tau I) {a e : ℝ} (ha : 0 < a) (he : 0 < e) (hea : e < a) (hea' : a ≤ a⁻¹ - e)
    (h3 : ∀ᵐ p ∂P, u p.1 ≤ v p.2 + ENNReal.ofReal e ∧ v p.2 ≤ u p.1 + ENNReal.ofReal e)
    (h4 : ∀ E ⊆ {y | u y ∈ areaWin e}, MeasurableSet E → B E ≤ P (Prod.fst ⁻¹' E) + ENNReal.ofReal e) :
    tau (Icc a a⁻¹) ≤ ENNReal.ofReal ((2 * a⁻¹ + 1) * e) + P {p | v p.2 ∈ areaWin a} := by
  let I : Set ℝ := Icc (a + e) (a⁻¹ - e)
  let E : Set Y := {y | (u y).toReal ∈ I}
  have hE : MeasurableSet E := hu.ennreal_toReal measurableSet_Icc
  have q2 : tau I ≤ P (Prod.fst ⁻¹' E) + ENNReal.ofReal e := by
    rw [← hB I measurableSet_Icc]
    refine h4 E (fun y hy => win_anti he hea.le ((win_iff ha _).2 ⟨?_, ?_⟩)) hE
    · have := hy.1; linarith
    · have := hy.2; linarith
  have q3 : P (Prod.fst ⁻¹' E) ≤ P {p | v p.2 ∈ areaWin a} := by
    refine measure_mono_ae ?_
    filter_upwards [h3] with p hp hpE
    exact win_move ha he hp.1 hp.2 hpE
  have q4 : tau (Icc a a⁻¹) ≤ tau I + ENNReal.ofReal (a⁻¹ * e) + ENNReal.ofReal (a⁻¹ * e) := by
    have c1 : Icc a a⁻¹ ⊆ I ∪ Icc a (a + e) ∪ Icc (a⁻¹ - e) a⁻¹ := fun w hw => by
      rcases le_total w (a + e) with h | h
      · exact Or.inl (Or.inr ⟨hw.1, h⟩)
      rcases le_total w (a⁻¹ - e) with h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inr ⟨h', hw.2⟩
    have c2 : tau (Icc a (a + e)) ≤ ENNReal.ofReal (a⁻¹ * e) := by
      have := tau_le (c := a + e) ha le_rfl
      rwa [add_sub_cancel_left] at this
    have c3 : tau (Icc (a⁻¹ - e) a⁻¹) ≤ ENNReal.ofReal (a⁻¹ * e) := by
      have := tau_le (c := a⁻¹) ha hea'
      rwa [sub_sub_cancel] at this
    exact (measure_mono c1).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl c2)) c3))
  have hi := inv_pos.2 ha
  calc tau (Icc a a⁻¹) ≤ tau I + ENNReal.ofReal (a⁻¹ * e) + ENNReal.ofReal (a⁻¹ * e) := q4
    _ ≤ (P {p | v p.2 ∈ areaWin a} + ENNReal.ofReal e) + ENNReal.ofReal (a⁻¹ * e) + ENNReal.ofReal (a⁻¹ * e) := by
      gcongr; exact q2.trans (by gcongr)
    _ = ENNReal.ofReal ((2 * a⁻¹ + 1) * e) + P {p | v p.2 ∈ areaWin a} := by
      rw [add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add he.le (by positivity), add_comm]
      congr 2; ring

end CriticalFK.P935
