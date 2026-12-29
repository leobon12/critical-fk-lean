import CriticalFK.P541Defs
import CriticalFK.P571Codes

/-! P541: the chosen tests exist (the squeeze of `P703.exists_test` with a bound for every buffer and the size of the support). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P30 CriticalFK.P703

theorem tests_two (c₀ c₁ cU : RegionCode) (k : ℕ) :
    tests (Encodable.encode (([c₀, c₁], cU, []) : TestCode)) k = bufferedTest ([c₀, c₁], cU, []) k := by
  simp [tests, testCode]

/-- Every crossing of the inner rectangle is accepted, for all buffers. -/
theorem inner_accepts {x : ℂ} {v : ℂ} (hv : v ≠ 0) {r L : ℝ} (hr : 0 < r) (hL0 : 0 < L) {c₀ c₁ cU : RegionCode}
    (h₀ : (pt '' box x r v (-L / 2) (-L / 2) (1 / 2) : Set ST1.Sphere) ⊆ region c₀ 0)
    (h₁ : (pt '' box x r v (L / 2) (L / 2) (1 / 2) : Set ST1.Sphere) ⊆ region c₁ 0)
    (hU : (pt '' box x r v (-L / 2) (L / 2) (1 / 2) : Set ST1.Sphere) ⊆ region cU 0)
    (k : ℕ) {γ : Curve ST2.Sphere} (hγ : γ ∈ S16.rectangleFamily x r L v) :
    (bufferedTest ([c₀, c₁], cU, []) k).Accepts (S12.curveRead γ) := by
  have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  replace h₀ := h₀.trans (P571.region_mono _ hk)
  replace h₁ := h₁.trans (P571.region_mono _ hk)
  replace hU := hU.trans (P571.region_mono _ hk)
  obtain ⟨h1, h2, h3⟩ := hγ
  have e1 : γ ⟨0, by norm_num⟩ ∈ (pt '' box x r v (-L / 2) (-L / 2) (1 / 2) : Set ST1.Sphere) := by
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
    refine ⟨_, ?_, e⟩
    obtain ⟨e1, e2⟩ := coords hr hv x (-1 * L / 2) t
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e1]; linarith
    · rw [e2]; exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have e2 : γ ⟨1, by norm_num⟩ ∈ (pt '' box x r v (L / 2) (L / 2) (1 / 2) : Set ST1.Sphere) := by
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h2
    refine ⟨_, ?_, e⟩
    obtain ⟨e1, e2⟩ := coords hr hv x (1 * L / 2) t
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e1]; linarith
    · rw [e2]; exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have hsub : ∀ {a b : ℝ}, -L / 2 ≤ a → b ≤ L / 2 →
      (pt '' box x r v a b (1 / 2) : Set ST1.Sphere) ⊆ pt '' box x r v (-L / 2) (L / 2) (1 / 2) :=
    fun ha hb => image_mono fun z hz => ⟨ha.trans hz.1, hz.2.1.trans hb, hz.2.2⟩
  have e3 : ∀ t : Time, γ t ∈ (pt '' box x r v (-L / 2) (L / 2) (1 / 2) : Set ST1.Sphere) := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      rw [this]; exact hsub le_rfl (by linarith) e1
    rcases eq_or_lt_of_le t.2.2 with h' | h'
    · have : t = ⟨1, by norm_num⟩ := Subtype.ext h'
      rw [this]; exact hsub (by linarith) le_rfl e2
    obtain ⟨_, ⟨s, hs, u, hu, rfl⟩, e⟩ := h3 t h h'
    refine ⟨_, ?_, e⟩
    obtain ⟨e1, e2⟩ := coords hr hv x s u
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; exact hs.1.le
    · rw [e1]; exact hs.2.le
    · rw [e2]; exact abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩
  rw [accepts_two]
  refine ⟨0, 1, zero_lt_one, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have := curveRead_time γ ⟨0, by norm_num⟩
    change S12.curveRead γ 0 = _ at this
    rw [this]; exact h₀ e1
  · have := curveRead_time γ ⟨1, by norm_num⟩
    change S12.curveRead γ 1 = _ at this
    rw [this]; exact h₁ e2
  · rintro _ ⟨t, ht, rfl⟩
    have := curveRead_time γ ⟨t, ht⟩
    change S12.curveRead γ t = _ at this
    rw [this]; exact hU (e3 _)

/-- Every accepted curve contains a crossing of the outer rectangle. -/
theorem outer_le {x : ℂ} {v : ℂ} (hv : v ≠ 0) {r r' L L' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hL' : 0 < L')
    {c₀ c₁ cU : RegionCode} {k : ℕ}
    (h₀ : region c₀ (1 / ((k : ℝ) + 1)) ⊆ (pt '' openBox x r v (-L) (-(r' * L' / (2 * r))) (r' / (2 * r)) : Set ST1.Sphere))
    (h₁ : region c₁ (1 / ((k : ℝ) + 1)) ⊆ (pt '' openBox x r v (r' * L' / (2 * r)) L (r' / (2 * r)) : Set ST1.Sphere))
    (hU : region cU (1 / ((k : ℝ) + 1)) ⊆ (pt '' openBox x r v (-L) L (r' / (2 * r)) : Set ST1.Sphere))
    (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    S16.imageEL f (S16.rectangleFamily x r' L' v) ≤ extremalLength (X := ST2.Sphere) roundArea
      (testFamily f (Encodable.encode (([c₀, c₁], cU, []) : TestCode)) k) := by
  set l : ℝ := r' * L' / (2 * r) with hl
  set c : ℝ := r' / (2 * r) with hc
  have hl0 : 0 < l := by positivity
  have hf : ∀ (Γ : Set (Curve ST2.Sphere)), S16.imageEL f Γ =
      extremalLength (X := ST2.Sphere) roundArea (S16.mappedFamily f Γ) := fun Γ => EL_metric _ _
  rw [hf]
  refine P30.comparison' (X := ST2.Sphere) roundArea fun γ hγ => ?_
  change (tests _ k).Accepts _ at hγ
  rw [tests_two, accepts_two] at hγ
  obtain ⟨a', b', hab', ha', hb', hpa, hpb, hconf⟩ := hγ
  set β : Curve ST1.Sphere := (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ
    with hβ
  have hin : ∀ t : Time, β t ∈ (pt '' openBox x r v (-L) L c : Set ST1.Sphere) := fun t =>
    hU (hconf ⟨t, t.2, curveRead_time _ t⟩)
  have hnp : ∀ t, β t ≠ pole := fun t => by
    obtain ⟨z, -, e⟩ := hin t; rw [← e]; exact OnePoint.coe_ne_infty z
  let p : Curve ℂ := ⟨fun t => val (β t), continuous_iff_continuousAt.2 fun t =>
    (continuousAt_val (hnp t)).comp β.continuous.continuousAt⟩
  have hp : ∀ t, pt (p t) = β t := fun t => pt_val (hnp t)
  have back : ∀ {W : Set ℂ} {t : Time}, β t ∈ (pt '' W : Set ST1.Sphere) → p t ∈ W := by
    rintro W t ⟨z, hz, e⟩
    have : p t = z := by change val (β t) = z; rw [← e]; rfl
    rwa [this]
  let a : Time := ⟨a', ha'⟩
  let b : Time := ⟨b', hb'⟩
  have hab : a < b := hab'
  have ha : along x r v (p a) < -l := (back (h₀ (by
    rwa [curveRead_time _ a] at hpa))).2.1
  have hb : l < along x r v (p b) := (back (h₁ (by
    rwa [curveRead_time _ b] at hpb))).1
  obtain ⟨s, t, -, hst, -, es, et, hint⟩ := P516.crossing_times
    ⟨fun t => along x r v (p t), (continuous_along x r v).comp p.continuous⟩ hab.le ha
    (by linarith : -l < l) hb
  have es' : along x r v (p s) = -l := es
  have et' : along x r v (p t) = l := et
  have hw : ∀ u, |r / r' * across x r v (p u)| < 1 / 2 := fun u => by
    have h := (back (hin u)).2.2
    rw [abs_mul, abs_of_pos (div_pos hr hr')]
    calc r / r' * |across x r v (p u)| < r / r' * c :=
          mul_lt_mul_of_pos_left h (div_pos hr hr')
      _ = 1 / 2 := by rw [hc]; field_simp
  have hlu : r / r' * l = L' / 2 := by rw [hl]; field_simp
  let g := P516.subclock s t hst.le
  refine ⟨γ.comp g, ⟨β.comp g, ⟨?_, ?_, ?_⟩, ?_⟩, g, Or.inl (P516.subclock_mono s t hst.le), rfl⟩
  · refine ⟨p s, ⟨r / r' * across x r v (p s), ?_, ?_⟩, ?_⟩
    · have := abs_lt.1 (hw s); constructor <;> linarith [this.1, this.2]
    · have e := of_coords' hr hr' hv x (p s)
      rw [es'] at e
      rw [show (-1 * L' / 2 : ℝ) = r / r' * -l by rw [mul_neg, hlu]; ring]
      exact e
    · change pt (p s) = β (g ⟨0, by norm_num⟩)
      rw [hp, show g ⟨0, by norm_num⟩ = s from P516.subclock_zero s t hst.le]
  · refine ⟨p t, ⟨r / r' * across x r v (p t), ?_, ?_⟩, ?_⟩
    · have := abs_lt.1 (hw t); constructor <;> linarith [this.1, this.2]
    · have e := of_coords' hr hr' hv x (p t)
      rw [et'] at e
      rw [show (1 * L' / 2 : ℝ) = r / r' * l by rw [hlu]; ring]
      exact e
    · change pt (p t) = β (g ⟨1, by norm_num⟩)
      rw [hp, show g ⟨1, by norm_num⟩ = t from P516.subclock_one s t hst.le]
  · intro u hu0 hu1
    have hu := P516.subclock_interior s t u hst hu0 hu1
    have hd : -l < along x r v (p (g u)) ∧ along x r v (p (g u)) < l := hint (g u) hu.1 hu.2
    have hpos := div_pos hr hr'
    have := abs_lt.1 (hw (g u))
    refine ⟨p (g u), ⟨r / r' * along x r v (p (g u)), ⟨?_, ?_⟩,
      r / r' * across x r v (p (g u)), ⟨by linarith [this.1], by linarith [this.2]⟩,
      of_coords' hr hr' hv x _⟩, hp _⟩
    · have := mul_lt_mul_of_pos_left hd.1 hpos; rw [mul_neg, hlu] at this; linarith
    · have := mul_lt_mul_of_pos_left hd.2 hpos; rw [hlu] at this; linarith
  · ext u; exact f.apply_symm_apply _

/-- The three regions, with one buffer from which on they lie in the outer boxes. -/
theorem exists_regions (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r L l c : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hlL : l < L / 2) (hc : 1 / 2 < c) : ∃ (c₀ c₁ cU : RegionCode) (k : ℕ),
      ((pt '' box x r v (-L / 2) (-L / 2) (1 / 2) : Set ST1.Sphere) ⊆ region c₀ 0 ∧
        (pt '' box x r v (L / 2) (L / 2) (1 / 2) : Set ST1.Sphere) ⊆ region c₁ 0 ∧
        (pt '' box x r v (-L / 2) (L / 2) (1 / 2) : Set ST1.Sphere) ⊆ region cU 0) ∧
      region c₀ (1 / ((k : ℝ) + 1)) ⊆ (pt '' openBox x r v (-L) (-l) c : Set ST1.Sphere) ∧
      region c₁ (1 / ((k : ℝ) + 1)) ⊆ (pt '' openBox x r v l L c : Set ST1.Sphere) ∧
      region cU (1 / ((k : ℝ) + 1)) ⊆ (pt '' openBox x r v (-L) L c : Set ST1.Sphere) := by
  have hop := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap
  have hcp : ∀ a b, IsCompact (pt '' box x r v a b (1 / 2) : Set ST1.Sphere) := fun a b =>
    (isCompact_box x hr hv a b _).image OnePoint.continuous_coe
  obtain ⟨c₀, k₀, h₀, h₀'⟩ := P571.exists_code (hcp (-L / 2) (-L / 2))
    (hop _ (isOpen_openBox x r v (-L) (-l) c)) (image_mono fun z hz =>
      ⟨by have := hz.1; linarith, by have := hz.2.1; linarith, hz.2.2.trans_lt hc⟩)
  obtain ⟨c₁, k₁, h₁, h₁'⟩ := P571.exists_code (hcp (L / 2) (L / 2))
    (hop _ (isOpen_openBox x r v l L c)) (image_mono fun z hz =>
      ⟨by have := hz.1; linarith, by have := hz.2.1; linarith, hz.2.2.trans_lt hc⟩)
  obtain ⟨cU, k₂, hU, hU'⟩ := P571.exists_code (hcp (-L / 2) (L / 2))
    (hop _ (isOpen_openBox x r v (-L) L c)) (image_mono fun z hz =>
      ⟨by have := hz.1; linarith, by have := hz.2.1; linarith, hz.2.2.trans_lt hc⟩)
  exact ⟨c₀, c₁, cU, max k₀ (max k₁ k₂), ⟨h₀, h₁, hU⟩, h₀' _ (le_max_left _ _),
    h₁' _ ((le_max_left _ _).trans (le_max_right _ _)), hU' _ ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem norm_le_of_box {r L c : ℝ} (hr : 0 < r) (hc : c ≤ 1) {z : ℂ} (hz : z ∈ openBox 0 r 1 (-L) L c) :
    ‖z‖ ≤ r * (L + 1) := by
  have e := of_coords hr one_ne_zero 0 z
  obtain ⟨h1, h2, h3⟩ := hz
  have h4 : |along 0 r 1 z| ≤ L := abs_le.2 ⟨h1.le, h2.le⟩
  rw [e, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hr.le
  simp only [mul_one, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
  linarith

theorem exists_isCode (m N : ℕ) : ∃ q, IsCode m N q := by
  set r : ℝ := 1 / ((m : ℝ) + 1) with hrd
  have hr : 0 < r := by positivity
  set t : ℝ := ((N : ℝ) + 3 / 2) / ((N : ℝ) + 1) with htd
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht1 : 1 < t := by rw [htd, one_lt_div (by positivity)]; linarith
  have ht2 : t ≤ 2 := by rw [htd, div_le_iff₀ (by positivity)]; linarith
  have hr' : 0 < r * t := by positivity
  have hl : r * t * ((N : ℝ) + 1) / (2 * r) = ((N : ℝ) + 3 / 2) / 2 := by
    rw [htd]; field_simp
  have hc : r * t / (2 * r) = t / 2 := by field_simp
  obtain ⟨c₀, c₁, cU, k, ⟨h₀, h₁, hU⟩, h₀', h₁', hU'⟩ := exists_regions 0 one_ne_zero (r := r)
    (L := (N : ℝ) + 2) (l := r * t * ((N : ℝ) + 1) / (2 * r)) (c := r * t / (2 * r)) hr (by positivity)
    (by rw [hl]; linarith) (by rw [hc]; linarith)
  refine ⟨Encodable.encode (([c₀, c₁], cU, []) : TestCode), ?_, ?_, k, fun f => ?_⟩
  · refine (iInter_subset _ k).trans ?_
    rw [tests_two]
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro w hw
    obtain ⟨w', hw', e⟩ := hU' hw
    obtain rfl : w' = w := OnePoint.coe_injective e
    have := norm_le_of_box hr (by rw [hc]; linarith) hw'
    rw [mem_closedBall_zero_iff]
    refine this.trans_eq ?_
    rw [hrd]; field_simp; ring
  · intro k f
    have hf : S16.imageEL f (S16.rectangleFamily 0 r ((N : ℝ) + 2) 1) =
      extremalLength (X := ST2.Sphere) roundArea (S16.mappedFamily f (S16.rectangleFamily 0 r ((N : ℝ) + 2) 1)) :=
        EL_metric _ _
    rw [hf]
    refine P30.extremalLength_anti _ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    change (tests _ k).Accepts _
    have e : (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp
        ((⟨f, f.continuous⟩ : C(ST2.Sphere, ST2.Sphere)).comp γ) = γ := by
      ext t; exact f.symm_apply_apply _
    rw [e, tests_two]
    exact inner_accepts one_ne_zero hr (by positivity) h₀ h₁ hU k hγ
  · exact outer_le one_ne_zero hr hr' (by positivity) h₀' h₁' hU' f

theorem isCode_code (m N : ℕ) : IsCode m N (code m N) := by
  rw [code, dite_eq_left (exists_isCode m N)]; exact (exists_isCode m N).choose_spec

end CriticalFK.P541
