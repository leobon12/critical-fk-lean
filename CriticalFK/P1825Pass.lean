import CriticalFK.P1785Limit

/-! P1825: passage to the limit for a statement "there is K₀ so that for all K ≥ K₀ there is a precision m so that for ALL
questions w of length K one of countably many closed relations holds". The precision does not depend on w; for every single w
finitely many of the relations suffice outside of small mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559 P1291

/-- Either the question w is not admissible at precision m, or one of the relations holds. -/
def Sound {X W A : Type*} (O : W → ℕ → Set X) (C : W → ℕ → A → Set X) (w : W) (m : ℕ) : Set X := (O w m)ᶜ ∪ ⋃ a, C w m a

theorem mem_sound {X W A : Type*} {O : W → ℕ → Set X} {C : W → ℕ → A → Set X} {w : W} {m : ℕ} {y : X} :
    y ∈ Sound O C w m ↔ (y ∈ O w m → ∃ a, y ∈ C w m a) := by
  unfold Sound
  rw [mem_union, mem_compl_iff, mem_iUnion]
  tauto

theorem measurable_sound {X W A : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Countable A]
    {O : W → ℕ → Set X} {C : W → ℕ → A → Set X} (hO : ∀ w m, IsOpen (O w m)) (hC : ∀ w m a, IsClosed (C w m a)) (w : W) (m : ℕ) :
    MeasurableSet (Sound O C w m) :=
  (hO w m).measurableSet.compl.union (.iUnion fun a => (hC w m a).measurableSet)

theorem pass {Ω : Type} [MeasurableSpace Ω] {c : FiniteChartCode} {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) (bound : ℕ) {W A : Type*} [Countable W]
    [Countable A] (size : W → ℕ) {O : W → ℕ → Set (BlockJoint c)} {C : W → ℕ → A → Set (BlockJoint c)}
    (hO : ∀ w m, IsOpen (O w m)) (hC : ∀ w m a, IsClosed (C w m a)) (mono : ∀ w, Monotone (Sound O C w))
    (tight : ∀ w m (η : ℝ≥0∞), 0 < η → ∃ B : Finset A, ∀ᶠ j in atTop, finiteChartMeasure p c bound j
      {z | finiteJointAt p F c j z ∈ O w m ∧ finiteJointAt p F c j z ∈ ⋃ a, C w m a ∧ ∀ a ∈ B, finiteJointAt p F c j z ∉ C w m a} ≤ η)
    (hf : ∀ᵐ z ∂limitChartMeasure p c bound, ∃ K₀, ∀ K ≥ K₀, ∃ m, ∀ᶠ j in atTop, ∀ w, size w = K →
      finiteJointAt p F c j z ∈ Sound O C w m) :
    ∀ᵐ y ∂limitChartJoint p L c bound, ∃ K₀, ∀ K ≥ K₀, ∃ m, ∀ w, size w = K → y ∈ Sound O C w m := by
  have hbo := (P1290.nice_joint c).bo
  have hop := hbo.opensMeasurable
  have hX : ∀ w m, MeasurableSet (Sound O C w m) := measurable_sound hO hC
  set ν := p.law.prod mosaicMarkLaw with hν
  set S := stableChartEvent p c bound with hSdef
  have hms : ∀ j, Measurable (p.finite j) := fun j => (hp.1.1.2.1 j).2.1
  have hS : MeasurableSet S := stable_measurable p hms c bound
  have hE : ∀ j, MeasurableSet (finiteChartEvent p c bound j) := fun j =>
    P1115.event_measurable p c bound j (hms j)
  obtain ⟨-, hfinS, -, hw, -⟩ := hp.2.2.2.2.2 c bound
  have hSfin : ν S ≠ ⊤ := by
    have h := hfinS.measure_univ_lt_top
    unfold limitChartMeasure at h
    rw [Measure.restrict_apply_univ] at h
    exact h.ne
  have hmass : Tendsto (fun j => ν (finiteChartEvent p c bound j)) atTop (𝓝 (ν S)) := by
    have h := P1290.mass_tendsto hw
    have e1 : limitChartJoint p L c bound univ = ν S := by
      change (limitChartMeasure p c bound).map (limitJointAt p L c) univ = _
      rw [Measure.map_apply (measurable_limitJointAt p F L hp c) .univ, preimage_univ]
      exact Measure.restrict_apply_univ _
    have e2 : ∀ j, finiteChartJoint p F c bound j univ = ν (finiteChartEvent p c bound j) := fun j => by
      change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) univ = _
      rw [Measure.map_apply (hm j) .univ, preimage_univ]
      exact Measure.restrict_apply_univ _
    rw [e1] at h
    exact h.congr e2
  have hoff := off_stable hE hS (fun x hx => hx) hSfin hmass
  -- samples and lengths for which no precision works
  let G : ℕ → ℕ → ℕ → Set (Ω × MosaicMarks) := fun K m J => ⋂ j ≥ J, ⋂ w : W, ⋂ _ : size w = K, finiteJointAt p F c j ⁻¹' Sound O C w m
  have hG : ∀ K m J, MeasurableSet (G K m J) := fun K m J =>
    .iInter fun j => .iInter fun _ => .iInter fun w => .iInter fun _ => hm j (hX w m)
  let D : ℕ → Set (Ω × MosaicMarks) := fun K₀ => S ∩ ⋃ K ≥ K₀, (⋃ m, ⋃ J, G K m J)ᶜ
  have hD : ∀ K₀, MeasurableSet (D K₀) := fun K₀ =>
    hS.inter (.iUnion fun K => .iUnion fun _ => (MeasurableSet.iUnion fun m => .iUnion fun J => hG K m J).compl)
  have hDanti : Antitone D := by
    rintro n m hnm z ⟨h1, h2⟩
    obtain ⟨K, hK, h2⟩ := mem_iUnion₂.1 h2
    exact ⟨h1, mem_iUnion₂.2 ⟨K, hnm.trans hK, h2⟩⟩
  have hD0 : Tendsto (fun n => ν (D n)) atTop (𝓝 0) := by
    have hzero : ν (⋂ n, D n) = 0 := by
      have h := (ae_restrict_iff' hS).1 hf
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
      intro hgood
      have hz := mem_iInter.1 hz
      obtain ⟨K₀, hK⟩ := hgood (hz 0).1
      obtain ⟨K, hK1, h2⟩ := mem_iUnion₂.1 (hz K₀).2
      obtain ⟨m, hev⟩ := hK K hK1
      obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
      exact h2 (mem_iUnion₂.2 ⟨m, J, by
        simp only [G, mem_iInter]; exact fun j hj w hw => hJ j hj w hw⟩)
    rw [← hzero]
    exact tendsto_measure_iInter_atTop (fun n => (hD n).nullMeasurableSet) hDanti
      ⟨0, ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)⟩
  refine ae_iff.2 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) zero_le)
  rw [zero_add]
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact le_top
  have h2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have h4 : 0 < η / 2 / 2 := ENNReal.half_pos h2.ne'
  obtain ⟨K₀, hK₀⟩ := (hD0.eventually_lt_const h2).exists
  -- all lengths between K₀ and K₁ at once
  have key : ∀ K₁, limitChartJoint p L c bound {y | ∃ K, K₀ ≤ K ∧ K ≤ K₁ ∧ ∀ m, ∃ w, size w = K ∧ y ∉ Sound O C w m} ≤ η := by
    intro K₁
    let B : ℕ → Set (Ω × MosaicMarks) := fun n => (S ∩ (D K₀)ᶜ) ∩ ⋃ j ≥ n, ⋃ w : W, ⋃ _ : K₀ ≤ size w ∧ size w ≤ K₁,
      finiteJointAt p F c j ⁻¹' (Sound O C w n)ᶜ
    have hB : ∀ n, MeasurableSet (B n) := fun n => (hS.inter (hD K₀).compl).inter
      (.iUnion fun j => .iUnion fun _ => .iUnion fun w => .iUnion fun _ => hm j (hX w n).compl)
    have hBanti : Antitone B := by
      rintro n m hnm z ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      simp only [mem_iUnion] at h2 ⊢
      obtain ⟨j, hj, w, hw, h2⟩ := h2
      exact ⟨j, hnm.trans hj, w, hw, fun h => h2 (mono w hnm h)⟩
    have hBzero : ⋂ n, B n = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hz := mem_iInter.1 hz
      obtain ⟨⟨hzS, hzD⟩, -⟩ := hz 0
      have hgood : ∀ K ≥ K₀, ∃ m J, z ∈ G K m J := by
        intro K hK
        by_contra hc
        push Not at hc
        exact hzD ⟨hzS, mem_iUnion₂.2 ⟨K, hK, fun h => by
          obtain ⟨m, J, h⟩ := mem_iUnion₂.1 h
          exact hc m J h⟩⟩
      choose! m J hmJ using hgood
      let n := (Finset.range (K₁+1)).sup fun K => max (m K) (J K)
      obtain ⟨-, h2⟩ := hz n
      simp only [mem_iUnion] at h2
      obtain ⟨j, hj, w, hw, h2⟩ := h2
      have hle : max (m (size w)) (J (size w)) ≤ n :=
        Finset.le_sup (f := fun K => max (m K) (J K)) (Finset.mem_range.2 (Nat.lt_succ_of_le hw.2))
      have h3 := hmJ (size w) hw.1
      simp only [G, mem_iInter] at h3
      exact h2 (mono w ((le_max_left _ _).trans hle) (h3 j ((le_max_right _ _).trans (hle.trans hj)) w rfl))
    have hB0 : Tendsto (fun n => ν (B n)) atTop (𝓝 0) := by
      rw [← measure_empty (μ := ν), ← hBzero]
      exact tendsto_measure_iInter_atTop (fun n => (hB n).nullMeasurableSet) hBanti
        ⟨0, ne_top_of_le_ne_top hSfin (measure_mono (inter_subset_left.trans inter_subset_left))⟩
    obtain ⟨n, hn⟩ := (hB0.eventually_lt_const h4).exists
    have hfin : ∀ᶠ j in atTop, finiteChartMeasure p c bound j
        {z | ∃ w, (K₀ ≤ size w ∧ size w ≤ K₁) ∧ finiteJointAt p F c j z ∉ Sound O C w n} ≤ η := by
      filter_upwards [hoff.eventually_lt_const h4, eventually_ge_atTop n] with j h1 hj
      have hset : MeasurableSet {z | ∃ w, (K₀ ≤ size w ∧ size w ≤ K₁) ∧ finiteJointAt p F c j z ∉ Sound O C w n} := by
        simp only [ofPred_exists]
        exact .iUnion fun w => (MeasurableSet.const _).inter (hm j (hX w n).compl)
      unfold finiteChartMeasure
      rw [Measure.restrict_apply hset]
      refine (measure_mono (t := D K₀ ∪ (finiteChartEvent p c bound j \ S ∪ B n)) ?_).trans ((measure_union_le _ _).trans ?_)
      · rintro z ⟨⟨w, hw, hz⟩, hzE⟩
        by_cases hzS : z ∈ S
        · by_cases hzD : z ∈ D K₀
          · exact .inl hzD
          · refine .inr (.inr ⟨⟨hzS, hzD⟩, ?_⟩)
            simp only [mem_iUnion]
            exact ⟨j, hj, w, hw, hz⟩
        · exact .inr (.inl ⟨hzE, hzS⟩)
      · exact (add_le_add hK₀.le ((measure_union_le _ _).trans ((add_le_add h1.le hn.le).trans (ENNReal.add_halves _).le))).trans
          (ENNReal.add_halves η).le
    -- finitely many questions
    have hW : ∀ V : Finset W, limitChartJoint p L c bound (⋃ w ∈ V, {y | (K₀ ≤ size w ∧ size w ≤ K₁) ∧ y ∉ Sound O C w n}) ≤ η := by
      intro V
      refine le_of_forall_pos_le_add fun η' hη' => ?_
      rcases eq_or_ne η' ⊤ with rfl | hηt'
      · simp
      obtain ⟨θ, hθ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hη'.ne' V
      choose T hT using fun w : V => tight w.1 n (θ w) (by exact_mod_cast hθ w)
      let U : Set (BlockJoint c) := ⋃ w : V, ⋃ _ : K₀ ≤ size w.1 ∧ size w.1 ≤ K₁, O w.1 n ∩ ⋂ a ∈ T w, (C w.1 n a)ᶜ
      have hU : IsOpen U := isOpen_iUnion fun w => isOpen_iUnion fun _ => (hO _ _).inter
        (isOpen_biInter_finset fun a _ => (hC _ _ a).isOpen_compl)
      refine (measure_mono fun y hy => ?_).trans (P1295.joint_open_le hp hm bound hU (ENNReal.add_ne_top.2 ⟨hηt, hηt'⟩) ?_)
      · simp only [mem_iUnion] at hy
        simp only [U, mem_iUnion]
        obtain ⟨w, hw, h1, h2⟩ := hy
        rw [mem_sound] at h2
        push Not at h2
        refine ⟨⟨w, hw⟩, h1, h2.1, ?_⟩
        simp only [mem_iInter]
        exact fun a _ h => h2.2 a h
      · filter_upwards [hfin, eventually_all.2 hT] with j h1 h3
        refine (measure_mono (t := _ ∪ ⋃ w : V, _) fun z hz => ?_).trans ((measure_union_le _ _).trans
          (add_le_add h1 (((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h3)).trans hsum.le)))
        simp only [U, mem_preimage, mem_iUnion] at hz
        obtain ⟨w, hw, h4, h5⟩ := hz
        simp only [mem_iInter] at h5
        by_cases hs : finiteJointAt p F c j z ∈ ⋃ a, C w.1 n a
        · exact .inr (mem_iUnion.2 ⟨w, h4, hs, fun a ha => h5 a ha⟩)
        · exact .inl ⟨w.1, hw, fun h => hs (mem_iUnion.2 (mem_sound.1 h h4))⟩
    have hdir : Directed (· ⊆ ·) fun V : Finset W => ⋃ w ∈ V, {y : BlockJoint c | (K₀ ≤ size w ∧ size w ≤ K₁) ∧ y ∉ Sound O C w n} := by
      intro V V'
      exact ⟨V ∪ V', biUnion_subset_biUnion_left fun w hw => Finset.mem_union_left _ hw,
        biUnion_subset_biUnion_left fun w hw => Finset.mem_union_right _ hw⟩
    refine (measure_mono (t := ⋃ V : Finset W, ⋃ w ∈ V, {y | (K₀ ≤ size w ∧ size w ≤ K₁) ∧ y ∉ Sound O C w n}) fun y hy => ?_).trans ?_
    · obtain ⟨K, h1, h2, h3⟩ := hy
      obtain ⟨w, hwK, h4⟩ := h3 n
      exact mem_iUnion.2 ⟨{w}, mem_iUnion₂.2 ⟨w, Finset.mem_singleton_self w, by rw [hwK]; exact ⟨h1, h2⟩, h4⟩⟩
    · rw [hdir.measure_iUnion]
      exact iSup_le hW
  have hmonoK : Monotone fun K₁ => {y : BlockJoint c | ∃ K, K₀ ≤ K ∧ K ≤ K₁ ∧ ∀ m, ∃ w, size w = K ∧ y ∉ Sound O C w m} := by
    rintro K K' hK y ⟨k, h1, h2, h3⟩
    exact ⟨k, h1, h2.trans hK, h3⟩
  refine (measure_mono (t := ⋃ K₁, {y : BlockJoint c | ∃ K, K₀ ≤ K ∧ K ≤ K₁ ∧ ∀ m, ∃ w, size w = K ∧ y ∉ Sound O C w m}) fun y hy => ?_).trans ?_
  · have hy : ¬ ∃ K₀, ∀ K ≥ K₀, ∃ m, ∀ w, size w = K → y ∈ Sound O C w m := hy
    push Not at hy
    obtain ⟨K, h1, h2⟩ := hy K₀
    exact mem_iUnion.2 ⟨K, K, h1, le_rfl, h2⟩
  · rw [hmonoK.measure_iUnion]
    exact iSup_le key

end CriticalFK.P1825
