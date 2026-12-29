import CriticalFK.P126Local
import CriticalFK.S06StatementsProxyLocal
import MoT.S03S2H

/-! U4.6-versions, p. 48: the local versions of `h` and `h + f`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2

/-- Near `z` the length `L'` is `e^c` times the length `L`, up to factors close to one. -/
def Near (L L' : (ℝ → ℂ) → ℝ → ℝ → ℝ≥0∞) (z : ℂ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) →
    (∀ t ∈ Icc a b, p t ∈ Metric.ball z ρ) → ex (c - ε) * L p a b ≤ L' p a b ∧ L' p a b ≤ ex (c + ε) * L p a b

theorem ex_mul_neg (a : ℝ) (x : ℝ≥0∞) : ex a * (ex (-a) * x) = x := by
  rw [← mul_assoc, ← ex_add, add_neg_cancel]; simp [ex]

theorem Near.symm {L L' : (ℝ → ℂ) → ℝ → ℝ → ℝ≥0∞} {z : ℂ} {c : ℝ} (h : Near L L' z c) : Near L' L z (-c) := by
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := h ε hε
  refine ⟨ρ, hρ, fun p a b hab hp hpS => ?_⟩
  obtain ⟨h1, h2⟩ := H p a b hab hp hpS
  constructor
  · have := mul_le_mul_right h2 (ex (-(c + ε)))
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · congr 2; ring
    · have := ex_mul_neg (-(c + ε)) (L p a b)
      rwa [neg_neg] at this
  · have := mul_le_mul_right h1 (ex (-(c - ε)))
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · have := ex_mul_neg (-(c - ε)) (L p a b)
      rw [neg_neg] at this; exact this.symm
    · congr 2; ring

theorem Near.trans {L L' L'' : (ℝ → ℂ) → ℝ → ℝ → ℝ≥0∞} {z : ℂ} {c d : ℝ} (h : Near L L' z c) (h' : Near L' L'' z d) :
    Near L L'' z (c + d) := by
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨ρ', hρ', H'⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨min ρ ρ', lt_min hρ hρ', fun p a b hab hp hpS => ?_⟩
  obtain ⟨h1, h2⟩ := H p a b hab hp fun t ht => Metric.ball_subset_ball (min_le_left _ _) (hpS t ht)
  obtain ⟨h3, h4⟩ := H' p a b hab hp fun t ht => Metric.ball_subset_ball (min_le_right _ _) (hpS t ht)
  constructor
  · rw [show c + d - ε = (d - ε / 2) + (c - ε / 2) by ring, ex_add, mul_assoc]
    exact (mul_le_mul_right h1 _).trans h3
  · rw [show c + d + ε = (d + ε / 2) + (c + ε / 2) by ring, ex_add, mul_assoc]
    exact h4.trans (mul_le_mul_right h2 _)

theorem Near.congr {L L₁ L' L₁' : (ℝ → ℂ) → ℝ → ℝ → ℝ≥0∞} {z : ℂ} {c : ℝ} (h : Near L L' z c) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (e : ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ Metric.ball z ρ₀) →
      L p a b = L₁ p a b ∧ L' p a b = L₁' p a b) : Near L₁ L₁' z c := by
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := h ε hε
  refine ⟨min ρ ρ₀, lt_min hρ hρ₀, fun p a b hab hp hpS => ?_⟩
  obtain ⟨e1, e2⟩ := e p a b hab hp fun t ht => Metric.ball_subset_ball (min_le_right _ _) (hpS t ht)
  rw [← e1, ← e2]
  exact H p a b hab hp fun t ht => Metric.ball_subset_ball (min_le_left _ _) (hpS t ht)

/-- A ball around a point in two balls. -/
theorem exists_small {z c c' : ℂ} {r r' : ℝ} (h : z ∈ Metric.ball c r) (h' : z ∈ Metric.ball c' r') :
    ∃ ρ > 0, Metric.ball z (2 * ρ) ⊆ Metric.ball c r ∩ Metric.ball c' r' := by
  obtain ⟨ρ, hρ, H⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter Metric.isOpen_ball) z ⟨h, h'⟩
  exact ⟨ρ / 2, half_pos hρ, by rwa [mul_div_cancel₀ ρ two_ne_zero]⟩

/-- **The local form.** -/
theorem loc_shift {G : Fun} {P P' : DistC → Prop} {U : Window} {x y : Fld U} {f : ℂ → ℝ} (hf : ContinuousOn f (points U))
    (e : y = x + regular U f) (hx : Loc (fun k => GP G k ∧ P k) U x) (hy : Loc (fun k => GP G k ∧ P' k) U y) {z : ℂ}
    (hz : z ∈ points U) : Near (length (localProxy U x)) (length (localProxy U y)) z (xi0 * f z) := by
  obtain ⟨c, r, k, h1, ⟨hk, -⟩, C⟩ := hx z hz
  obtain ⟨c', r', k', h1', ⟨hk', -⟩, C'⟩ := hy z hz
  obtain ⟨ρ, hρ, hs⟩ := exists_small h1 h1'
  have s1 : ballW z ρ ≤ ballW c r := fun w hw => (hs (Metric.ball_subset_ball (by linarith) hw)).1
  have s2 : ballW z ρ ≤ ballW c' r' := fun w hw => (hs (Metric.ball_subset_ball (by linarith) hw)).2
  have hcU : ballW c r ≤ U := Metric.ball_subset_closedBall.trans C.sub
  have hcU' : ballW c' r' ≤ U := Metric.ball_subset_closedBall.trans C'.sub
  have hf1 : ContinuousOn f (Metric.ball z (2 * ρ)) := hf.mono fun w hw => hcU (hs hw).1
  let f₀ := cutF (r' := ρ) (r := 2 * ρ) (by linarith) f hf1
  have hf₀ : ∀ w ∈ Metric.ball z ρ, f₀ w = f w := fun w hw => cutF_eq _ hf1 (Metric.mem_ball.1 hw).le
  have eq : restrictTo (ballW z ρ) k' = restrictTo (ballW z ρ) (addFun k f₀) := by
    rw [restrictTo_add, ← rest_restrictTo s2, ← C'.eq, rest_rest s2 hcU', e, rest_add (s2.trans hcU'),
      ← rest_restrictTo s1, ← C.eq, rest_rest s1 hcU, rest_reg (s1.trans hcU) (loc_cont hf)]
    congr 1
    exact reg_congr fun w hw => (hf₀ w hw).symm
  have hN : Near (length (mt k)) (length (mt (addFun k f₀))) z (xi0 * f z) := by
    intro ε hε
    have := hk.weyl_length f₀ z hε
    rwa [hf₀ z (Metric.mem_ball_self hρ)] at this
  refine hN.congr hρ fun p a b hab hp hpS => ⟨(C.len p a b hab hp fun t ht => s1 (hpS t ht)).symm, ?_⟩
  rw [C'.len p a b hab hp fun t ht => s2 (hpS t ht)]
  exact ((hk.add f₀).length_eq hk' eq.symm hab hp hpS)

/-! ### Components -/

/-- The component of `z`. -/
def comp (U : Window) (z : ℂ) : Window := ⟨connectedComponentIn (points U) z, U.isOpen.connectedComponentIn⟩

theorem comp_le (U : Window) (z : ℂ) : comp U z ≤ U := connectedComponentIn_subset _ _

theorem comp_conn {U : Window} {z : ℂ} (hz : z ∈ points U) : IsConnected (points (comp U z)) :=
  isConnected_connectedComponentIn_iff.2 hz

theorem comp_eq {U : Window} {z w : ℂ} (h : w ∈ points (comp U z)) : comp U z = comp U w :=
  TopologicalSpace.Opens.ext (connectedComponentIn_eq h)

theorem path_comp {U : Window} (p : InteriorPath (points U)) : ∀ t ∈ Icc (0 : ℝ) 1, p.1 t ∈ points (comp U (p.1 0)) := by
  have h := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image p.1 p.1.continuous.continuousOn
  have h1 := h.subset_connectedComponentIn (F := points U) (mem_image_of_mem _ (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
    (by rintro _ ⟨t, ht, rfl⟩; exact p.2 t ht)
  exact fun t ht => h1 (mem_image_of_mem _ ht)

/-- Every property which holds almost surely for each component holds for all components at once. -/
theorem all_comp {α : Type} [MeasurableSpace α] {μ : Measure α} {U : Window} {A : Window → α → Prop}
    (h : ∀ z ∈ points U, ∀ᵐ x ∂μ, A (comp U z) x) : ∀ᵐ x ∂μ, ∀ z ∈ points U, A (comp U z) x := by
  have h1 : ∀ᵐ x ∂μ, ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ points U → A (comp U (TopologicalSpace.denseSeq ℂ n)) x :=
    ae_all_iff.2 fun n => by
      by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ points U
      · filter_upwards [h _ hn] with x hx _ using hx
      · exact ae_of_all _ fun x hx => absurd hx hn
  filter_upwards [h1] with x hx z hz
  obtain ⟨n, hw⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (comp U z).isOpen
    ⟨z, mem_connectedComponentIn hz⟩
  rw [comp_eq hw]
  exact hx n (comp_le U z hw)

/-- In a component the local version is a metric and measures paths as the version of the window. -/
theorem comp_ae (hV : LocalVersion localProxy) {U : Window} {μ : Measure (Fld U)} (H : LocGFF U μ) :
    ∀ᵐ x ∂μ, ∀ z ∈ points U, InteriorMetric (points (comp U z)) (localProxy (comp U z) (restrictField (comp U z) x)) ∧
      ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ points (comp U z)) →
        length (localProxy U x) p a b = length (localProxy (comp U z) (restrictField (comp U z) x)) p a b := by
  refine all_comp (A := fun C x => InteriorMetric (points C) (localProxy C (restrictField C x)) ∧
    ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ points C) →
      length (localProxy U x) p a b = length (localProxy C (restrictField C x)) p a b) fun z hz => ?_
  have h1 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField (comp_le U z)).aemeasurable
    (hV.2.1 _ _ (loc_rest (comp_le U z) H) (comp_conn hz))
  filter_upwards [h1, hV.2.2 U _ (comp_le U z) μ H] with x h1 h2
  exact ⟨h1, fun p a b hab hp hpC => all_of_01 h1.1 h2 hab hp hpC⟩

/-- The local comparison gives the weighted length, for paths in one component. -/
theorem weighted_of_near {C C' : Set ℂ} {D D' : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) (h' : IsTri C' D') {p q : ℝ → ℂ}
    (hp : ContinuousOn p (Icc 0 1)) (hpC : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ C) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ C') {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ C)
    (H : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ ρ > 0, ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ t ∈ Icc a b, p t ∈ Metric.ball (p t₀) ρ) →
      ex (φ (p t₀) - ε) * length D p a b ≤ length D' q a b ∧ length D' q a b ≤ ex (φ (p t₀) + ε) * length D p a b) :
    length D' q 0 1 = darb (length D p) fun t => ex (φ (p t)) := by
  refine darb_eq (φ := fun t => φ (p t)) (additive_length h hpC) (additive_length h' hq) (fun a h1 h2 => length_self h (hpC a ⟨h1, h2⟩))
    (fun a h1 h2 => length_self h' (hq a ⟨h1, h2⟩)) (hφ.comp hp hpC) fun t₀ ht₀ ε hε => ?_
  obtain ⟨ρ, hρ, H1⟩ := H t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 (hp t₀ ht₀ (Metric.ball_mem_nhds _ hρ))
  refine ⟨δ, hδ, fun s t hs ht hst h1 h2 => H1 s t hs.1 hst ht.2 fun u hu => hδN ⟨?_, hs.1.trans hu.1, hu.2.trans ht.2⟩⟩
  have a1 := abs_lt.1 h1; have a2 := abs_lt.1 h2
  rw [Metric.mem_ball, Real.dist_eq]
  exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **U4.6-versions.** -/
theorem U4_6_versions_repaired_of (h1 : CriticalFK.S06.D4_6_proxy_repaired) : CriticalFK.S06.U4_6_versions_repaired := by
  intro Ω _ P _ U h g f hh hg Hh Hg hf
  obtain ⟨hN, -, -, -, -, -, -, hV⟩ := h1
  obtain ⟨G, hG⟩ := exists_gp hN
  have hT : AS fun _ => True := fun _ _ _ _ _ _ => ae_of_all _ fun _ => trivial
  filter_upwards [hf, ae_of_ae_map hh.aemeasurable (loc_ae hV hG hT Hh), ae_of_ae_map hg.aemeasurable (loc_ae hV hG hT Hg),
    ae_of_ae_map hh.aemeasurable (comp_ae hV Hh), ae_of_ae_map hg.aemeasurable (comp_ae hV Hg)] with ω ⟨hc, he⟩ L1 L2 C1 C2 p
  have hp0 : p.1 0 ∈ points U := p.2 0 (by simp)
  have hpC := path_comp p
  obtain ⟨i1, l1⟩ := C1 _ hp0
  obtain ⟨i2, l2⟩ := C2 _ hp0
  have hpc : ContinuousOn p.1 (Icc 0 1) := p.1.continuous.continuousOn
  rw [l2 _ _ _ zero_le_one hpc hpC, weightedLength_eq]
  refine (weighted_of_near (φ := fun z => xi0 * f ω z) (isTri_of_interior i1) (isTri_of_interior i2) hpc hpC hpC
    ((continuousOn_const.mul hc).mono (comp_le U _)) fun t₀ ht₀ ε hε => ?_).trans ?_
  · obtain ⟨ρ, hρ, H⟩ := loc_shift hc he L1 L2 (p.2 t₀ ht₀) ε hε
    refine ⟨ρ, hρ, fun a b ha hab hb hpS => ?_⟩
    have s : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
    rw [← l1 _ _ _ hab (hpc.mono s) fun t ht => hpC t (s ht), ← l2 _ _ _ hab (hpc.mono s) fun t ht => hpC t (s ht)]
    exact H _ _ _ hab (hpc.mono s) hpS
  · refine darb_congr (fun s t hs hst ht => ?_) fun _ _ => rfl
    have ss : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs ht
    exact (l1 _ _ _ hst (hpc.mono ss) fun u hu => hpC u (ss hu)).symm

end CriticalFK.P126
