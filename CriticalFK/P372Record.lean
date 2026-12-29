import CriticalFK.P372Regularization

/-! P372. The compact ordered record of walks of bounded cost in a fixed compact set: points,
budgets and ranges at the countably many rational marks converge along one subsequence. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17 TopologicalSpace

theorem exists_record {Ω : Type*} {O : Window} {W : ℕ → Type*} (E : PassageData Ω O W)
    (hpos : E.PositiveUnits) (hE : OrderedWalkLaws E) (ω : Ω) (K : Set O) (B : ℝ≥0)
    (hK : IsCompact K) (w : (j : ℕ) → W j)
    (h : ∀ j, E.available ω j (w j) ∧ range (E.draw ω j (w j)) ⊆ K ∧ E.cost ω j (w j) ≤ B) :
    ∃ (r : ℕ → ℕ) (x y : O) (R : CertificateRecord O),
      StrictMono r ∧ R.Coherent K x y B ∧ RealizesRecord (E.subsequence r) ω R := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let k : ℕ → MarkTime → ℕ := fun j => markIndex (E.edges ω j (w j))
  have hkm : ∀ j, Monotone (k j) := fun j => markIndex_mono _
  have hkle : ∀ j q, k j q ≤ E.edges ω j (w j) := fun j => markIndex_le _
  have L : ∀ j a b, a ≤ b → b ≤ E.edges ω j (w j) → _ := fun j =>
    (hE.1 ω j (w j) (h j).1).2.2.1
  -- points
  have hpt : ∀ j q, E.vertex ω j (w j) (k j q) ∈ K := fun j q => by
    have := L j _ _ (hkle j q) le_rfl
    exact (h j).2.1 (this.2.2.2.2 ⟨0, this.2.2.1⟩)
  let p : ℕ → MarkTime → K := fun j q => ⟨_, hpt j q⟩
  -- budgets
  have hcost : ∀ j q, ((k j q : ℝ) / E.denominator j).toNNReal ∈ Icc (0 : ℝ≥0) B := fun j q => by
    refine ⟨zero_le, ?_⟩
    have h1 := (h j).2.2
    unfold PassageData.cost at h1
    rw [ENNReal.ofReal, ENNReal.coe_le_coe] at h1
    refine le_trans (Real.toNNReal_le_toNNReal ?_) h1
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (hkle j q)) (hpos j).le
  let c : ℕ → MarkTime → Icc (0 : ℝ≥0) B := fun j q => ⟨_, hcost j q⟩
  -- ranges
  have hrg : ∀ j (a b : MarkTime),
      range (E.draw ω j (E.part j (w j) (k j (a ⊓ b)) (k j (a ⊔ b)))) ⊆ K := fun j a b =>
    ((L j _ _ (hkm j inf_le_sup) (hkle j _)).2.2.2.2).trans (h j).2.1
  let S : ℕ → MarkTime × MarkTime → NonemptyCompacts K := fun j ab =>
    ⟨⟨Subtype.val ⁻¹' range (E.draw ω j (E.part j (w j) (k j (ab.1 ⊓ ab.2)) (k j (ab.1 ⊔ ab.2)))),
      (isCompact_range (ContinuousMap.continuous _)).isClosed.preimage continuous_subtype_val
        |>.isCompact⟩,
      ⟨⟨_, hrg j ab.1 ab.2 ⟨0, rfl⟩⟩, ⟨0, rfl⟩⟩⟩
  have hSm : ∀ j a b, a ≤ b → ∀ x : K, x ∈ S j (a, b) ↔
      x.1 ∈ range (E.draw ω j (E.part j (w j) (k j a) (k j b))) := fun j a b hab x => by
    change x.1 ∈ range (E.draw ω j (E.part j (w j) (k j (a ⊓ b)) (k j (a ⊔ b)))) ↔ _
    rw [inf_eq_left.2 hab, sup_eq_right.2 hab]
  obtain ⟨⟨P, C, T⟩, r, hr, hlim⟩ := CompactSpace.tendsto_subseq
    (fun j => ((p j, c j, S j) :
      (MarkTime → K) × (MarkTime → Icc (0 : ℝ≥0) B) × (MarkTime × MarkTime → NonemptyCompacts K)))
  rw [Prod.tendsto_iff, Prod.tendsto_iff] at hlim
  obtain ⟨hP, hC, hT⟩ := hlim
  have hP := fun q => tendsto_pi_nhds.1 hP q
  have hC : ∀ q, Tendsto (fun n => (c (r n) q).1) atTop (𝓝 (C q).1) := fun q =>
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 hC q)
  have hT := fun ab => tendsto_pi_nhds.1 hT ab
  simp only [Function.comp_apply] at hP hC hT
  let R : CertificateRecord O := ⟨fun q => (P q).1, fun q => (C q).1,
    fun a b => Subtype.val '' (T (a, b) : Set K)⟩
  refine ⟨r, (P 0).1, (P 1).1, R, hr, ⟨hK, rfl, rfl, ?_, (C 1).2.2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine tendsto_nhds_unique (hC 0) (tendsto_const_nhds.congr fun n => ?_)
    simp [c, k, markIndex_zero]
  · intro a b hab
    refine le_of_tendsto_of_tendsto' (hC a) (hC b) fun n => ?_
    exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right
      (Nat.cast_le.2 (hkm _ hab)) (hpos _).le)
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · intro a b hab
    refine ⟨(T (a, b)).isCompact.image continuous_subtype_val, ⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩
    · refine mem_of_tendsto_compacts (hP a) (hT (a, b)) fun n => (hSm _ a b hab _).2 ?_
      exact ⟨0, (L _ _ _ (hkm _ hab) (hkle _ _)).2.2.1⟩
    · refine mem_of_tendsto_compacts (hP b) (hT (a, b)) fun n => (hSm _ a b hab _).2 ?_
      exact ⟨1, (L _ _ _ (hkm _ hab) (hkle _ _)).2.2.2.1⟩
  · intro a b d hab hbd
    have h1 : T (a, d) = T (a, b) ⊔ T (b, d) := by
      refine tendsto_nhds_unique (hT (a, d))
        (((NonemptyCompacts.lipschitz_sup.continuous.tendsto (T (a, b), T (b, d))).comp
          ((hT (a, b)).prodMk_nhds (hT (b, d)))).congr fun n => ?_)
      refine SetLike.ext fun x => ?_
      simp only [Function.comp_apply]
      rw [hSm _ a d (hab.trans hbd), range_split hE (h _).1 (hkm _ hab) (hkm _ hbd) (hkle _ _),
        mem_union, ← hSm _ a b hab, ← hSm _ b d hbd]
      exact Iff.rfl
    change Subtype.val '' (T (a, d) : Set K) = _
    rw [h1, NonemptyCompacts.coe_sup, image_union]
  · intro n s hs hs0 hs1 V hV ε η hε hη
    have e1 : ∀ᶠ j in atTop, ∀ a, dist (E.vertex ω (r j) (w (r j)) (k (r j) (s a))) (P (s a)).1
        < ε := eventually_all.2 fun a =>
      (tendsto_iff_dist_tendsto_zero.1 (hP (s a))).eventually (gt_mem_nhds (by exact_mod_cast hε))
    have e2 : ∀ᶠ j in atTop, ∀ a b, a ≤ b → range (E.draw ω (r j) (E.part (r j) (w (r j))
        (k (r j) (s a)) (k (r j) (s b)))) ⊆ V a b := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases hab : a ≤ b
      · have ho : IsOpen {A : NonemptyCompacts K | (A : Set K) ⊆ Subtype.val ⁻¹' V a b} :=
          NonemptyCompacts.isOpen_subsets_of_isOpen
            ((hV a b hab).1.preimage continuous_subtype_val)
        have hm := (hT (s a, s b)).eventually (ho.mem_nhds (image_subset_iff.1 (hV a b hab).2))
        filter_upwards [hm] with j hj _ y hy
        have hyK : y ∈ K := (h _).2.1 ((L _ _ _ (hkm _ (hs hab)) (hkle _ _)).2.2.2.2 hy)
        exact hj ((hSm _ _ _ (hs hab) ⟨y, hyK⟩).2 hy)
      · exact Eventually.of_forall fun _ h => absurd h hab
    have e3 : ∀ᶠ j in atTop, ∀ a b, (c (r j) (s b)).1 - (c (r j) (s a)).1 <
        (C (s b)).1 - (C (s a)).1 + η :=
      eventually_all.2 fun a => eventually_all.2 fun b =>
        ((hC (s b)).sub (hC (s a))).eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
    filter_upwards [e1, e2, e3] with j h1 h2 h3
    refine ⟨w (r j), fun a => k (r j) (s a), (h _).1, fun a b hab => hkm _ (hs hab), ?_, ?_, h1,
      fun a b hab => ⟨(L _ _ _ (hkm _ (hs hab)) (hkle _ _)).1, h2 a b hab, ?_⟩⟩
    · simp only [hs0]; exact markIndex_zero _
    · simp only [hs1]; exact markIndex_one _
    · have he := (L (r j) _ _ (hkm _ (hs hab)) (hkle _ (s b))).2.1
      have hc : E.cost ω (r j) (E.part (r j) (w (r j)) (k (r j) (s a)) (k (r j) (s b))) =
          (((c (r j) (s b)).1 - (c (r j) (s a)).1 : ℝ≥0) : ℝ≥0∞) := by
        unfold PassageData.cost
        rw [he, Nat.cast_sub (hkm _ (hs hab)), sub_div,
          ENNReal.ofReal_sub _ (div_nonneg (Nat.cast_nonneg _) (hpos _).le), ENNReal.coe_sub]
        rfl
      refine (le_of_eq hc).trans ?_
      exact_mod_cast (h3 a b).le

/-- U9.regularization. No hypotheses. -/
theorem U9_regularization_of : S17.U9_regularization := by
  refine ⟨fun Ω _ μ _ A B _ _ h => measure_le_liminf μ A B h, ?_, ?_⟩
  · intro Ω O W E ω K V x y t h hV hKV _ hE ε η hε hη
    exact certificate_realized h hV hKV hE hε hη
  · intro Ω O W E hpos hE ω K B hK w h
    exact exists_record E hpos hE ω K B hK w h

end CriticalFK.P372
