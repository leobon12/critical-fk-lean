import CriticalFK.P703Quad
import CriticalFK.P516Codes
import CriticalFK.P516Topology

/-! P703: a rational buffered test lies between a rectangle and a slightly shorter and wider one
(p. 149, "strict rectangles, squeezed between buffered tests"). -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P703
open CriticalFK.S15 CriticalFK.P30 CriticalFK.I01

theorem curveRead_time (γ : Curve ST1.Sphere) (t : Time) :
    S12.curveRead γ t = γ t := by simp [S12.curveRead, t.property]

/-- A test with two ports and no further condition. -/
theorem accepts_two (c₀ c₁ cU : RegionCode) (k : ℕ) (p : ℝ → ST1.Sphere) :
    (bufferedTest ([c₀, c₁], cU, []) k).Accepts p ↔ ∃ s t : ℝ, s < t ∧ s ∈ Icc (0 : ℝ) 1 ∧
      t ∈ Icc (0 : ℝ) 1 ∧ p s ∈ region c₀ (1 / ((k : ℝ) + 1)) ∧
      p t ∈ region c₁ (1 / ((k : ℝ) + 1)) ∧ p '' Icc 0 1 ⊆ region cU (1 / ((k : ℝ) + 1)) := by
  constructor
  · rintro ⟨vis, hvis, hports, hconf, -⟩
    let i₀ : Fin (bufferedTest ([c₀, c₁], cU, []) k).ports := ⟨0, by simp [bufferedTest]⟩
    let i₁ : Fin (bufferedTest ([c₀, c₁], cU, []) k).ports := ⟨1, by simp [bufferedTest]⟩
    exact ⟨vis i₀, vis i₁, hvis (show i₀ < i₁ from Nat.zero_lt_one), (hports i₀).1, (hports i₁).1,
      (hports i₀).2, (hports i₁).2, hconf⟩
  · rintro ⟨s, t, hst, hs, ht, h0, h1, hU⟩
    refine ⟨fun i => if i.val = 0 then s else t, ?_, ?_, hU, ?_⟩
    · intro a b hab
      have hab' : a.val < b.val := hab
      have hb : b.val < 2 := b.2
      have e1 : a.val = 0 := by omega
      have e2 : b.val ≠ 0 := by omega
      simpa only [e1, e2, ite_true, ite_false] using hst
    · rintro ⟨i, hi⟩
      have hi' : i < 2 := hi
      interval_cases i
      · exact ⟨hs, h0⟩
      · exact ⟨ht, h1⟩
    · intro q hq
      have : (bufferedTest ([c₀, c₁], cU, []) k).subpaths = [] := by simp [bufferedTest]
      rw [this] at hq
      exact absurd hq (List.not_mem_nil)

/-- Coordinates of the rectangle: `along` its axis and `across` it, in units of `r`. -/
def along (x : ℂ) (r : ℝ) (v z : ℂ) : ℝ := ((z - x) / ((r : ℂ) * v)).re
def across (x : ℂ) (r : ℝ) (v z : ℂ) : ℝ := ((z - x) / ((r : ℂ) * v)).im

theorem continuous_along (x : ℂ) (r : ℝ) (v : ℂ) : Continuous (along x r v) := by
  unfold along; fun_prop
theorem continuous_across (x : ℂ) (r : ℝ) (v : ℂ) : Continuous (across x r v) := by
  unfold across; fun_prop

theorem coords {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : v ≠ 0) (x : ℂ) (s t : ℝ) :
    along x r v (x + (r : ℂ) * ((s : ℂ) * v + (t : ℂ) * (Complex.I * v))) = s ∧
      across x r v (x + (r : ℂ) * ((s : ℂ) * v + (t : ℂ) * (Complex.I * v))) = t := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have e : (x + (r : ℂ) * ((s : ℂ) * v + (t : ℂ) * (Complex.I * v)) - x) / ((r : ℂ) * v) =
      s + t * Complex.I := by field_simp; ring
  constructor
  · rw [along, e]; simp
  · rw [across, e]; simp

theorem of_coords {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : v ≠ 0) (x z : ℂ) :
    z = x + (r : ℂ) * ((along x r v z : ℂ) * v + (across x r v z : ℂ) * (Complex.I * v)) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have e := Complex.re_add_im ((z - x) / ((r : ℂ) * v))
  have e2 : (r : ℂ) * ((along x r v z : ℂ) * v + (across x r v z : ℂ) * (Complex.I * v)) =
      (r : ℂ) * v * ((along x r v z : ℂ) + (across x r v z : ℂ) * Complex.I) := by ring
  rw [e2, along, across, e]
  field_simp
  ring

/-- The same rectangle in units of another width. -/
theorem of_coords' {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {v : ℂ} (hv : v ≠ 0) (x z : ℂ) :
    z = x + (r' : ℂ) * (((r / r' * along x r v z : ℝ) : ℂ) * v +
      ((r / r' * across x r v z : ℝ) : ℂ) * (Complex.I * v)) := by
  have h : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
  conv_lhs => rw [of_coords hr hv x z]
  push_cast
  field_simp

/-- The buffered family of a homeomorphism: curves of the image, read back in the source. -/
def testFamily (f : ST1.Sphere ≃ₜ ST1.Sphere) (q k : ℕ) : Set (Curve ST1.Sphere) :=
  {γ | (tests q k).Accepts (S12.curveRead
    ((⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ))}

def box (x : ℂ) (r : ℝ) (v : ℂ) (a b c : ℝ) : Set ℂ :=
  {z | a ≤ along x r v z ∧ along x r v z ≤ b ∧ |across x r v z| ≤ c}

def openBox (x : ℂ) (r : ℝ) (v : ℂ) (a b c : ℝ) : Set ℂ :=
  {z | a < along x r v z ∧ along x r v z < b ∧ |across x r v z| < c}

theorem isOpen_openBox (x : ℂ) (r : ℝ) (v : ℂ) (a b c : ℝ) : IsOpen (openBox x r v a b c) :=
  (isOpen_lt continuous_const (continuous_along x r v)).inter
    ((isOpen_lt (continuous_along x r v) continuous_const).inter
      (isOpen_lt (continuous_across x r v).abs continuous_const))

theorem isCompact_box (x : ℂ) {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : v ≠ 0) (a b c : ℝ) :
    IsCompact (box x r v a b c) := by
  have h : IsCompact ((fun p : ℝ × ℝ => x + (r : ℂ) * ((p.1 : ℂ) * v +
      (p.2 : ℂ) * (Complex.I * v))) '' (Icc a b ×ˢ Icc (-c) c)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  convert h using 1
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(along x r v z, across x r v z), ⟨⟨h1, h2⟩, abs_le.1 h3⟩, (of_coords hr hv x z).symm⟩
  · rintro ⟨⟨s, t⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨e1, e2⟩ := coords hr hv x s t
    exact ⟨by rw [e1]; exact h1.1, by rw [e1]; exact h1.2, by rw [e2]; exact abs_le.2 h2⟩

/-- **The squeeze.** One test and one buffer work for all homeomorphisms. -/
theorem exists_test (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r r' L L' : ℝ} (hr : 0 < r) (hrr : r < r')
    (hL' : 0 < L') (hLL : r' * L' < r * L) :
    ∃ q k : ℕ, ∀ f : ST1.Sphere ≃ₜ ST1.Sphere,
      S16.imageEL f (S16.rectangleFamily x r' L' v) ≤
          extremalLength (X := ST2.Sphere) roundArea (testFamily f q k) ∧
        extremalLength (X := ST2.Sphere) roundArea (testFamily f q k) ≤
          S16.imageEL f (S16.rectangleFamily x r L v) := by
  have hr' : 0 < r' := hr.trans hrr
  -- half length and half width of the outer rectangle, in units of `r`
  set l : ℝ := r' * L' / (2 * r) with hl
  set c : ℝ := r' / (2 * r) with hc
  have hl0 : 0 < l := by positivity
  have hlL : l < L / 2 := by rw [hl, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hc1 : 1 / 2 < c := by rw [hc, div_lt_div_iff₀ two_pos (by positivity)]; linarith
  have hop := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap
  have hcp : ∀ a b, IsCompact (pt '' box x r v a b (1 / 2) : Set ST1.Sphere) := fun a b =>
    (isCompact_box x hr hv a b _).image OnePoint.continuous_coe
  obtain ⟨c₀, δ₀, hδ₀, h₀⟩ := P516.region_sandwich (hcp (-L / 2) (-L / 2))
    (hop _ (isOpen_openBox x r v (-L) (-l) c)) (image_mono fun z hz =>
      ⟨by have := hz.1; linarith, by have := hz.2.1; linarith, hz.2.2.trans_lt hc1⟩)
  obtain ⟨c₁, δ₁, hδ₁, h₁⟩ := P516.region_sandwich (hcp (L / 2) (L / 2))
    (hop _ (isOpen_openBox x r v l L c)) (image_mono fun z hz =>
      ⟨by have := hz.1; linarith, by have := hz.2.1; linarith, hz.2.2.trans_lt hc1⟩)
  obtain ⟨cU, δU, hδU, hU⟩ := P516.region_sandwich (hcp (-L / 2) (L / 2))
    (hop _ (isOpen_openBox x r v (-L) L c)) (image_mono fun z hz =>
      ⟨by have := hz.1; linarith, by have := hz.2.1; linarith, hz.2.2.trans_lt hc1⟩)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ₀ (lt_min hδ₁ hδU))
  have hs : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  replace h₀ := h₀ _ hs (hk.le.trans (min_le_left _ _))
  replace h₁ := h₁ _ hs (hk.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  replace hU := hU _ hs (hk.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let code : TestCode := ([c₀, c₁], cU, [])
  have hcode : tests (Encodable.encode code) k = bufferedTest ([c₀, c₁], cU, []) k := by
    simp [tests, testCode, code]
  refine ⟨Encodable.encode code, k, fun f => ?_⟩
  have hf : ∀ (Γ : Set (Curve ST2.Sphere)), S16.imageEL f Γ =
      extremalLength (X := ST2.Sphere) roundArea (S16.mappedFamily f Γ) := fun Γ => EL_metric _ _
  rw [hf, hf]
  constructor
  · -- every accepted curve contains a crossing of the outer rectangle
    refine P30.comparison' (X := ST2.Sphere) roundArea fun γ hγ => ?_
    change (tests _ k).Accepts _ at hγ
    rw [hcode, accepts_two] at hγ
    obtain ⟨a', b', hab', ha', hb', hpa, hpb, hconf⟩ := hγ
    set β : Curve ST1.Sphere := (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ
      with hβ
    have hin : ∀ t : Time, β t ∈ (pt '' openBox x r v (-L) L c : Set ST1.Sphere) := fun t =>
      hU.2 (hconf ⟨t, t.2, curveRead_time _ t⟩)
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
    have ha : along x r v (p a) < -l := (back (h₀.2 (by
      rwa [curveRead_time _ a] at hpa))).2.1
    have hb : l < along x r v (p b) := (back (h₁.2 (by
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
  · -- every crossing of the inner rectangle is accepted
    refine P30.extremalLength_anti _ ?_
    rintro _ ⟨γ, ⟨h1, h2, h3⟩, rfl⟩
    change (tests _ k).Accepts _
    rw [hcode]
    have hγ : (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp
        ((⟨f, f.continuous⟩ : C(ST2.Sphere, ST2.Sphere)).comp γ) = γ := by
      ext t; exact f.symm_apply_apply _
    rw [hγ]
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
    have hL0 : 0 < L := by linarith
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
      rw [this]; exact h₀.1 e1
    · have := curveRead_time γ ⟨1, by norm_num⟩
      change S12.curveRead γ 1 = _ at this
      rw [this]; exact h₁.1 e2
    · rintro _ ⟨t, ht, rfl⟩
      have := curveRead_time γ ⟨t, ht⟩
      change S12.curveRead γ t = _ at this
      rw [this]; exact hU.1 (e3 _)

end CriticalFK.P703
