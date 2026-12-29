import CriticalFK.P203PlanData
import CriticalFK.P203Kernels
import CriticalFK.P1166Loops

/-! P1241: averaging finitely many fair signs of the disk loops, with an event on the
unsigned tree which decides which slots are occupied. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P203

theorem measurable_unsignedTree : Measurable unsignedTree := by
  have h : Measurable fun o : Option S10.Wall => o.map Wall.loop := by
    refine measurable_generateFrom fun A hA => ?_
    rcases hA with rfl | ⟨B, hB, rfl⟩
    · have he : (fun o : Option S10.Wall => o.map Wall.loop) ⁻¹' {none} =
          {o : Option S10.Wall | o.isSome}ᶜ := by
        ext o; cases o <;> simp
      rw [he]
      exact P204.measurableSet_isSome.compl
    · have he : (fun o : Option S10.Wall => o.map Wall.loop) ⁻¹' (some '' B) =
          some '' (Wall.loop ⁻¹' B) := by
        ext o; cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨_, P206.measurable_wallCode.fst hB, rfl⟩)
  exact measurable_pi_iff.2 fun n => h.comp (measurable_pi_apply n)

/-- The loop in a slot; a constant loop in a missing slot. -/
def slotLoop (T : UnsignedTree) (n : ℕ) : ST3.Loop := (T n).getD defaultWall.loop

theorem measurable_slotLoop (n : ℕ) : Measurable fun T : UnsignedTree => slotLoop T n :=
  (P204.measurable_option_getD _).comp (measurable_pi_apply n)

theorem measurableSet_occupied (n : ℕ) : MeasurableSet {T : UnsignedTree | (T n).isSome} :=
  P204.measurableSet_isSome.preimage (measurable_pi_apply n)

/-- The signs are fair given the unsigned tree. -/
structure Fair {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → UnsignedTree)
    (σ : X → ℕ → Bool) : Prop where
  tree : Measurable T
  sign : Measurable σ
  fair : ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i → ∀ B : Set UnsignedTree,
    MeasurableSet B → (∀ x, T x ∈ B → ∀ k, (T x (i k)).isSome) → ∀ ε : Fin n → Bool,
      μ {x | T x ∈ B ∧ ∀ k, σ x (i k) = ε k} = (1 / 2 : ℝ≥0∞) ^ n * μ {x | T x ∈ B}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → UnsignedTree} {σ : X → ℕ → Bool}

theorem sum_signs {n : ℕ} (g : Fin n → Bool → ℂ) :
    ∑ ε : Fin n → Bool, (1 / 2 : ℂ) ^ n * ∏ k, g k (ε k) = ∏ k, (g k true + g k false) / 2 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) (fun k b => g k b)
  rw [Fintype.piFinset_univ] at h
  rw [← Finset.mul_sum, ← h, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  ring

theorem fair_integral (hf : Fair μ T σ) {n : ℕ} {i : Fin n → ℕ} (hi : Function.Injective i)
    {O : Set UnsignedTree} (hO : MeasurableSet O)
    (ho : ∀ t ∈ O, ∀ k, (t (i k)).isSome)
    {g : Fin n → UnsignedTree → Bool → ℂ} (hg : ∀ k b, Measurable fun t => g k t b)
    (h1 : ∀ k t b, ‖g k t b‖ ≤ 1) :
    ∫ x in T ⁻¹' O, ∏ k, g k (T x) (σ x (i k)) ∂μ =
      ∫ x in T ⁻¹' O, ∏ k, (g k (T x) true + g k (T x) false) / 2 ∂μ := by
  let f : (Fin n → Bool) → UnsignedTree → ℂ := fun ε t => ∏ k, g k t (ε k)
  have hfm (ε) : Measurable (f ε) := Finset.measurable_fun_prod _ fun k _ => hg k _
  have hf1 (ε t) : ‖f ε t‖ ≤ 1 := by
    change ‖∏ k, g k t (ε k)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => h1 k t _
  have hO' : MeasurableSet (T ⁻¹' O) := hf.tree hO
  let E : (Fin n → Bool) → Set X := fun ε => {x | T x ∈ O ∧ ∀ k, σ x (i k) = ε k}
  have hE (ε) : MeasurableSet (E ε) := by
    refine hO'.inter ?_
    have : {x | ∀ k, σ x (i k) = ε k} = ⋂ k, {x | σ x (i k) = ε k} := by ext; simp
    change MeasurableSet {x | ∀ k, σ x (i k) = ε k}
    rw [this]
    exact MeasurableSet.iInter fun k =>
      ((measurable_pi_apply (i k)).comp hf.sign) (measurableSet_singleton (ε k))
  have hU : T ⁻¹' O = ⋃ ε, E ε := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨fun k => σ x (i k), h, fun _ => rfl⟩, fun ⟨_, h⟩ => h.1⟩
  have hd : Pairwise (Function.onFun Disjoint E) := fun ε δ hne => by
    refine disjoint_left.2 fun x h1 h2 => hne (funext fun k => (h1.2 k).symm.trans (h2.2 k))
  have hmap (ε) : (μ.restrict (E ε)).map T = (1 / 2 : ℝ≥0∞) ^ n • (μ.restrict (T ⁻¹' O)).map T := by
    ext C hC
    rw [Measure.map_apply hf.tree hC, Measure.smul_apply, Measure.map_apply hf.tree hC,
      Measure.restrict_apply (hf.tree hC), Measure.restrict_apply (hf.tree hC), smul_eq_mul]
    have h := hf.fair n i hi (C ∩ O) (hC.inter hO) (fun x hx => ho _ hx.2) ε
    convert h using 2
    swap
    · rfl
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have hint (ε) : ∫ x in E ε, ∏ k, g k (T x) (σ x (i k)) ∂μ =
      (1 / 2 : ℂ) ^ n * ∫ x in T ⁻¹' O, f ε (T x) ∂μ := by
    calc _ = ∫ x in E ε, f ε (T x) ∂μ := by
          refine setIntegral_congr_fun (hE ε) fun x hx => ?_
          exact Finset.prod_congr rfl fun k _ => by rw [hx.2 k]
      _ = ∫ t, f ε t ∂(μ.restrict (E ε)).map T :=
          (integral_map hf.tree.aemeasurable (hfm ε).aestronglyMeasurable).symm
      _ = _ := by
          rw [hmap, integral_smul_measure,
            integral_map hf.tree.aemeasurable (hfm ε).aestronglyMeasurable]
          simp [ENNReal.toReal_pow, Complex.real_smul]
  have hfi (ε) : IntegrableOn (fun x => f ε (T x)) (T ⁻¹' O) μ :=
    Integrable.of_bound ((hfm ε).comp hf.tree).aestronglyMeasurable 1 (ae_of_all _ fun x => hf1 _ _)
  have hii (ε) : IntegrableOn (fun x => ∏ k, g k (T x) (σ x (i k))) (E ε) μ := by
    refine ((hfi ε).mono_set (fun x hx => hx.1)).congr ?_
    filter_upwards [ae_restrict_mem (hE ε)] with x hx
    exact Finset.prod_congr rfl fun k _ => by rw [hx.2 k]
  conv_lhs => rw [hU]
  rw [integral_iUnion_fintype hE hd hii]
  simp_rw [hint, ← integral_const_mul]
  rw [← integral_finsetSum _ fun ε _ => (hfi ε).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact sum_signs fun k b => g k (T x) b

/-- Phase of a sign. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

theorem cis_average (r : ℝ) : (cis (sg true * r) + cis (sg false * r)) / 2 = (Real.cos r : ℂ) := by
  unfold cis sg
  rw [Complex.ofReal_cos, Complex.cos]
  congr 2 <;> · congr 1; push_cast; simp

/-- **Average of all signs but one.** The slots are named by an injective map. -/
theorem fair_finset (hf : Fair μ T σ) {ι : Type} {e : ι → ℕ} (he : Function.Injective e)
    {s : ι} {F : Finset ι} (hs : s ∉ F) {K : UnsignedTree → Bool → ℂ}
    (hK : ∀ b, Measurable fun t => K t b) (hK1 : ∀ t b, ‖K t b‖ ≤ 1)
    {r : ι → UnsignedTree → ℝ} (hr : ∀ u, Measurable (r u)) :
    ∫ x in {x | (T x (e s)).isSome}, K (T x) (σ x (e s)) *
        ∏ u ∈ F, (if (T x (e u)).isSome then cis (sg (σ x (e u)) * r u (T x)) else 1) ∂μ =
      ∫ x in {x | (T x (e s)).isSome}, K (T x) (σ x (e s)) *
        ∏ u ∈ F, (if (T x (e u)).isSome then (Real.cos (r u (T x)) : ℂ) else 1) ∂μ := by
  let O : Finset ι → Set UnsignedTree := fun J =>
    {t | (t (e s)).isSome ∧ ∀ u ∈ F, ((t (e u)).isSome ↔ u ∈ J)}
  have hO (J) : MeasurableSet (O J) := by
    refine (measurableSet_occupied (e s)).inter ?_
    have : {t : UnsignedTree | ∀ u ∈ F, ((t (e u)).isSome ↔ u ∈ J)} =
        ⋂ u ∈ F, {t : UnsignedTree | (t (e u)).isSome ↔ u ∈ J} := by ext; simp
    change MeasurableSet {t : UnsignedTree | ∀ u ∈ F, ((t (e u)).isSome ↔ u ∈ J)}
    rw [this]
    refine Finset.measurableSet_biInter _ fun u _ => ?_
    exact (measurableSet_occupied (e u)).iff (MeasurableSet.const _)
  have hU : {x | (T x (e s)).isSome} = ⋃ J ∈ F.powerset, T ⁻¹' O J := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun h => ⟨F.filter fun u => (T x (e u)).isSome, ?_, h, fun u hu => ?_⟩,
      fun ⟨_, _, h⟩ => h.1⟩
    · exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
    · simp [hu]
  have hd : Set.Pairwise (F.powerset : Set (Finset ι)) (Function.onFun Disjoint fun J => T ⁻¹' O J) := by
    intro J hJ J' hJ' hne
    refine disjoint_left.2 fun x h1 h2 => hne (Finset.ext fun u => ?_)
    have hJ := Finset.mem_powerset.1 (Finset.mem_coe.1 hJ)
    have hJ' := Finset.mem_powerset.1 (Finset.mem_coe.1 hJ')
    exact ⟨fun h => (h2.2 u (hJ h)).1 ((h1.2 u (hJ h)).2 h),
      fun h => (h1.2 u (hJ' h)).1 ((h2.2 u (hJ' h)).2 h)⟩
  have hsig (n) : Measurable fun x => σ x n := (measurable_pi_apply n).comp hf.sign
  have hbool {k : UnsignedTree → Bool → ℂ} (hk : ∀ b, Measurable fun t => k t b) (n : ℕ) :
      Measurable fun x => k (T x) (σ x n) := by
    have h : Measurable fun y : UnsignedTree × Bool => k y.1 y.2 :=
      measurable_from_prod_countable_left hk
    exact h.comp (hf.tree.prodMk (hsig n))
  have hcm (u : ι) (b : Bool) : Measurable fun t => cis (sg b * r u t) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((hr u).const_mul _)
  have hcos (u : ι) : Measurable fun t => (Real.cos (r u t) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_cos.comp (hr u))
  have hcos1 (y : ℝ) : ‖(Real.cos y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact Real.abs_cos_le_one _
  -- integrability of both sides on every piece
  have hint {k : ι → UnsignedTree → Bool → ℂ} (hk : ∀ u b, Measurable fun t => k u t b)
      (hk1 : ∀ u t b, ‖k u t b‖ ≤ 1) (J : Finset ι) :
      IntegrableOn (fun x => K (T x) (σ x (e s)) *
        ∏ u ∈ F, (if (T x (e u)).isSome then k u (T x) (σ x (e u)) else 1)) (T ⁻¹' O J) μ := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · refine ((hbool hK _).mul (Finset.measurable_fun_prod _ fun u _ => ?_)).aestronglyMeasurable
      exact (hbool (hk u) _).ite (hf.tree (measurableSet_occupied (e u))) measurable_const
    · rw [norm_mul, norm_prod]
      refine (mul_le_mul (hK1 _ _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => ?_)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans (one_mul (1 : ℝ)).le
      split_ifs
      · exact hk1 _ _ _
      · simp
  -- on one piece the product runs over the occupied slots
  have hpiece {k : ι → UnsignedTree → Bool → ℂ} (hk : ∀ u b, Measurable fun t => k u t b)
      (hk1 : ∀ u t b, ‖k u t b‖ ≤ 1) {J : Finset ι} (hJ : J ⊆ F) :
      ∫ x in T ⁻¹' O J, K (T x) (σ x (e s)) *
        ∏ u ∈ F, (if (T x (e u)).isSome then k u (T x) (σ x (e u)) else 1) ∂μ =
      ∫ x in T ⁻¹' O J, (K (T x) true + K (T x) false) / 2 *
        ∏ u ∈ J, (k u (T x) true + k u (T x) false) / 2 ∂μ := by
    have hsJ : s ∉ J := fun h => hs (hJ h)
    let I := insert s J
    let q : Fin I.card ≃ I := I.equivFin.symm
    let g : ι → UnsignedTree → Bool → ℂ := fun u => if u = s then K else k u
    have hgs : g s = K := ite_eq_left rfl
    have hgu {u : ι} (hu : u ∈ J) : g u = k u := ite_eq_right fun h => hsJ (by rwa [← h])
    have hprod (a : ι → ℂ) : ∏ j : Fin I.card, a (q j).val = a s * ∏ u ∈ J, a u := by
      rw [q.prod_comp (fun u : I => a u.val), Finset.prod_coe_sort I a,
        Finset.prod_insert hsJ]
    have h := fair_integral hf (i := fun j => e (q j).val)
      (he.comp (Subtype.val_injective.comp q.injective)) (hO J) (fun t ht j => by
        rcases Finset.mem_insert.1 (q j).property with h | h
        · rw [h]; exact ht.1
        · exact (ht.2 _ (hJ h)).2 h)
      (g := fun j => g (q j).val) (fun j b => by
        dsimp only [g]; split_ifs
        · exact hK b
        · exact hk _ b)
      (fun j t b => by
        dsimp only [g]; split_ifs
        · exact hK1 t b
        · exact hk1 _ t b)
    have hl (x) := hprod fun u => g u (T x) (σ x (e u))
    have hr' (x) := hprod fun u => (g u (T x) true + g u (T x) false) / 2
    simp only [hl, hr', hgs] at h
    calc _ = _ := ?_
      _ = _ := h
      _ = _ := ?_
    · refine setIntegral_congr_fun (hf.tree (hO J)) fun x hx => ?_
      congr 1
      rw [← Finset.prod_subset hJ (fun u hu hn => ?_)]
      · refine Finset.prod_congr rfl fun u hu => ?_
        rw [ite_eq_left ((hx.2 u (hJ hu)).2 hu), hgu hu]
      · exact ite_eq_right fun h => hn ((hx.2 u hu).1 h)
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      congr 1
      exact Finset.prod_congr rfl fun u hu => by rw [hgu hu]
  have m1 : ∀ u b, Measurable fun t => (fun (u : ι) t b => cis (sg b * r u t)) u t b := hcm
  have b1 : ∀ u t b, ‖(fun (u : ι) t b => cis (sg b * r u t)) u t b‖ ≤ 1 :=
    fun u t b => (Lib.N27_1Fin.norm_cis_one _).le
  have m2 : ∀ (u : ι) (b : Bool), Measurable fun t =>
    (fun (u : ι) t (_ : Bool) => (Real.cos (r u t) : ℂ)) u t b := fun u _ => hcos u
  have b2 : ∀ (u : ι) t (b : Bool),
    ‖(fun (u : ι) t (_ : Bool) => (Real.cos (r u t) : ℂ)) u t b‖ ≤ 1 := fun u t b => hcos1 _
  rw [hU, integral_biUnion_finset _ (fun J _ => hf.tree (hO J)) hd fun J _ => hint m1 b1 J,
    integral_biUnion_finset _ (fun J _ => hf.tree (hO J)) hd fun J _ => hint m2 b2 J]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJ' := Finset.mem_powerset.1 hJ
  refine (hpiece m1 b1 hJ').trans (Eq.trans ?_ (hpiece m2 b2 hJ').symm)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [cis_average]
  ring

end CriticalFK.P1241
