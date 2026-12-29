import CriticalFK.P557Pieces
import CriticalFK.P326Charge
import CriticalFK.P29Overlap
import CriticalFK.P571Modulus
import CriticalFK.S15DefsCharts

/-! P557, deterministic part of U8.5-advance (p. 146), second half: a finite cover by good rings gives a density
which charges every ordered piece of every path in the chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.P571

/-- Rings between the circles of radii r/2 and 3r; a hole has radius r/4, an enlarged disk 4r. -/
def ringGeometry : ShellGeometry := ⟨1/2, 3, 1/4, 4, 1/100, 2, 20, 0⟩

theorem ringGeometry_valid : ringGeometry.Valid := by
  simp only [ShellGeometry.Valid, ringGeometry]; norm_num

section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- One density `f` for the ring with centre z and radius r at one stage. -/
structure RingDensity (A : Measure X) (ψ : C(X, ℂ)) (D : Set X) (b : ℝ) (z : ℂ) (r : ℝ) (f : X → ℝ≥0∞) : Prop where
  meas : Measurable f
  chart : ∀ x ∉ D, f x = 0
  supp : ∀ x, f x ≠ 0 → ψ x ∈ Metric.ball z (4 * r)
  cost : ENNReal.ofReal b * energy A f ≤ 4
  charge : ∀ γ : Curve X, range γ ⊆ D → (∃ s t : Time, dist (ψ (γ s)) z ≤ r / 2 ∧ 3 * r ≤ dist (ψ (γ t)) z) →
    1 ≤ lineIntegral f γ

/-- The charge of a finite family of rings which covers U often. -/
theorem piece_charge {A : Measure X} {ψ : C(X, ℂ)} {D : Set X} {b : ℝ} {U : Set ℂ} {N m : ℕ} (hN : 1 ≤ N)
    {z : Fin m → ℂ} {r : Fin m → ℝ} {f : Fin m → X → ℝ≥0∞} {β e : ℝ} (hβ : 0 ≤ β) (he : 0 ≤ e)
    (hr : ∀ s, 0 < r s) (hre : ∀ s, r s ≤ e) (hf : ∀ s, RingDensity A ψ D b (z s) (r s) (f s))
    (hc : ∀ x ∈ U, β * N ≤ ((Finset.univ.filter fun s => x ∈ Metric.ball (z s) (r s / 4)).card : ℝ))
    (γ : Curve X) (hγ : range γ ⊆ D) (hU : range (ψ ∘ γ) ⊆ U) :
    ENNReal.ofReal (2 * β * dist (ψ (γ ⟨0, by norm_num⟩)) (ψ (γ ⟨1, by norm_num⟩)) - 16 * β * e) ≤
      lineIntegral (chargeDensity N fun s x => ENNReal.ofReal (r s) * f s x) γ := by
  set d := dist (ψ (γ ⟨0, by norm_num⟩)) (ψ (γ ⟨1, by norm_num⟩)) with hd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_or_gt d (8 * e) with hsmall | hbig
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]; exact zero_le
  have hsum := radii_sum Finset.univ z r (fun s _ => hr s) (ψ.comp γ) (m := β * N) (by positivity)
    (fun t => hc _ (hU ⟨t, rfl⟩))
  set S' := Finset.univ.filter (fun s => ∃ t, (ψ.comp γ) t ∈ Metric.ball (z s) (r s / 4))
  have hone : ∀ s ∈ S', 1 ≤ lineIntegral (f s) γ := by
    intro s hs
    obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hs).2
    have ht' : dist (ψ (γ t)) (z s) < r s / 4 := Metric.mem_ball.1 ht
    have h3 : 3 * r s ≤ dist (ψ (γ ⟨0, by norm_num⟩)) (z s) ∨ 3 * r s ≤ dist (ψ (γ ⟨1, by norm_num⟩)) (z s) := by
      by_contra h
      push Not at h
      have := dist_triangle_right (ψ (γ ⟨0, by norm_num⟩)) (ψ (γ ⟨1, by norm_num⟩)) (z s)
      have := hre s
      linarith [h.1, h.2, hr s]
    have h2 : dist (ψ (γ t)) (z s) ≤ r s / 2 := by linarith [hr s]
    rcases h3 with h3 | h3
    · exact (hf s).charge γ hγ ⟨t, _, h2, h3⟩
    · exact (hf s).charge γ hγ ⟨t, _, h2, h3⟩
  have hint : lineIntegral (chargeDensity N fun s x => ENNReal.ofReal (r s) * f s x) γ =
      (N : ℝ≥0∞)⁻¹ * ∑ s, ENNReal.ofReal (r s) * lineIntegral (f s) γ := by
    simp only [lineIntegral, chargeDensity]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun s _ => (hf s).meas.const_mul _),
      lintegral_finsetSum _ fun s _ => (hf s).meas.const_mul _]
    simp only [lintegral_const_mul _ (hf _).meas]
  rw [hint]
  calc _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ s ∈ S', r s) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 2 * β * d ≤ (N : ℝ)⁻¹ * ∑ s ∈ S', r s := by
          rw [inv_mul_eq_div, le_div_iff₀ hN0]
          calc _ = 2 * (β * N) * d := by ring
            _ ≤ _ := hsum
        nlinarith [mul_nonneg hβ he]
    _ = (N : ℝ≥0∞)⁻¹ * ∑ s ∈ S', ENNReal.ofReal (r s) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun s _ => (hr s).le]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ∑ s ∈ S', ENNReal.ofReal (r s) * lineIntegral (f s) γ := by
        gcongr with s hs
        exact le_mul_of_one_le_right zero_le (hone s hs)
    _ ≤ _ := by
        gcongr
        exact Finset.subset_univ _

/-- Energy of the total density: `U8_5_charge` with the overlap of the enlarged disks. -/
theorem cover_energy {A : Measure X} {ψ : C(X, ℂ)} {D : Set X} {b : ℝ} (hb : 0 < b) {V : Set ℂ}
    (hV : MeasurableSet V) (hVf : volume V ≠ ∞) {N m M : ℕ} (hN : 1 ≤ N)
    {z : Fin m → ℂ} {r : Fin m → ℝ} {label : Fin m → ℤ} {f : Fin m → X → ℝ≥0∞}
    (hr : ∀ s, 0 < r s) (hl : ∀ s, (N : ℤ) ≤ label s ∧ label s ≤ 2 * N)
    (hf : ∀ s, RingDensity A ψ D b (z s) (r s) (f s))
    (hsub : ∀ s, Metric.ball (z s) (4 * r s) ⊆ V)
    (ho : ∀ (i : ℤ) (w : ℂ), (Finset.univ.filter fun s => label s = i ∧ w ∈ Metric.ball (z s) (4 * r s)).card ≤ M) :
    ENNReal.ofReal b * energy A (chargeDensity N fun s x => ENNReal.ofReal (r s) * f s x) ≤
      ENNReal.ofReal (16 * M ^ 2) * volume V := by
  have hrad : ∀ i, (∑ s ∈ Finset.univ.filter (fun s => label s = i), (r s) ^ 2) ≤ M * (volume V).toReal := by
    intro i
    have h1 := P29.sum_measure_le_mul_of_multiplicity volume (Finset.univ.filter (fun s => label s = i))
      (fun s => Metric.ball (z s) (4 * r s)) M hV (fun _ _ => Metric.isOpen_ball.measurableSet)
      (fun s _ => hsub s) (fun w => by rw [Finset.filter_filter]; exact ho i w)
    have h2 : ENNReal.ofReal (∑ s ∈ Finset.univ.filter (fun s => label s = i), (r s) ^ 2) ≤
        (M : ℝ≥0∞) * volume V := by
      refine le_trans ?_ h1
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by have := hr s; positivity)]
      have h3 : (1 : ℝ≥0∞) ≤ (NNReal.pi : ℝ≥0∞) := by
        exact_mod_cast (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      refine (ENNReal.ofReal_le_ofReal ?_).trans (le_mul_of_one_le_right zero_le h3)
      nlinarith [hr s]
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by simp) hVf)] at h2
    simpa [ENNReal.toReal_mul] using h2
  have h := P326.U8_5_charge_of X A m N M label r (fun s x => ENNReal.ofReal (r s) * f s x) b 4
    (M * (volume V).toReal) hN hb (by norm_num) (by positivity) hl
    (fun s => (hf s).meas.const_mul _)
    (fun i x => (Finset.card_le_card (fun s hs => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hs
      exact Finset.mem_filter.2 ⟨h1, h2, (hf s).supp x (right_ne_zero_of_mul h3)⟩)).trans (ho i (ψ x)))
    hrad (fun s => by
      rw [energy_smul A _ (hf s).meas, ← ENNReal.ofReal_pow (hr s).le]
      calc _ = ENNReal.ofReal (r s ^ 2) * (ENNReal.ofReal b * energy A (f s)) := by ring
        _ ≤ ENNReal.ofReal (r s ^ 2) * 4 := by gcongr; exact (hf s).cost
        _ = _ := by rw [mul_comm, ENNReal.ofReal_mul (by norm_num)]; norm_num)
  refine h.trans (le_of_eq ?_)
  rw [show (4 : ℝ) * M * 4 * (M * (volume V).toReal) = 16 * M ^ 2 * (volume V).toReal by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hVf]

theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (by gcongr)

/-- What the probabilistic part gives at one sample: for every large N a finite set of rings with labels in
[N,2N], radii at most e^{-aN}, bounded overlap for each label, each point of K in at least βN holes, and for each
ring a density from some stage on. -/
def RingCover (A : ℕ → Measure X) (ψ : ℕ → C(X, ℂ)) (D : ℕ → Set X) (b : ℕ → ℝ) (K : Set ℂ) (β a : ℝ) (M : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ S : Finset Shell, OverlapAtMost ringGeometry M S ∧
    ShellCoverage ringGeometry K β a N (Finset.Icc (N : ℤ) (2 * N))
      (fun s => ∀ᶠ j in atTop, ∃ f, RingDensity (A j) (ψ j) (D j) (b j) s.center s.radius f) S

theorem budget_of_cover {A : ℕ → Measure X} {ψ : ℕ → C(X, ℂ)} {D : ℕ → Set X} {b : ℕ → ℝ} (hb : ∀ j, 0 < b j)
    {K U : Set ℂ} (hU : Bornology.IsBounded U) (hUK : U ⊆ K) {β a : ℝ} (hβ : 0 < β) {M : ℕ}
    (h : RingCover A ψ D b K β a M) :
    DensityBudgetOn A ψ D b U (2 * β) (16 * M ^ 2 + 16 * β + 5) a := by
  set C : ℝ := 16 * M ^ 2 + 16 * β + 5 with hC
  filter_upwards [h, eventually_ge_atTop 1] with N ⟨S, hov, hS, hcov⟩ hN
  set e := Real.exp (-a * N) with he
  have he0 : 0 < e := Real.exp_pos _
  -- only rings whose hole meets U
  let S₁ := S.filter fun s => ∃ u ∈ U, u ∈ shellHole ringGeometry s
  let E := S₁.equivFin
  let s : Fin S₁.card → Shell := fun i => (E.symm i).val
  have hsm : ∀ i, s i ∈ S₁ := fun i => (E.symm i).2
  have hsS : ∀ i, s i ∈ S := fun i => (Finset.mem_filter.1 (hsm i)).1
  have hsinj : Function.Injective s := fun i j hij => E.symm.injective (Subtype.ext hij)
  have hcard : ∀ (P : Shell → Prop), (Finset.univ.filter fun i => P (s i)).card = (S₁.filter P).card := by
    intro P
    rw [← Finset.card_image_of_injective _ hsinj]
    congr 1; ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hsm i, hi⟩
    · rintro ⟨hy, hP⟩; exact ⟨E ⟨y, hy⟩, by simpa [s] using hP, by simp [s]⟩
  have hall : ∀ᶠ j in atTop, ∀ i, ∃ f, RingDensity (A j) (ψ j) (D j) (b j) (s i).center (s i).radius f :=
    eventually_all.2 fun i => (hS _ (hsS i)).2.2.2
  have hhole : ∀ t : Shell, shellHole ringGeometry t = Metric.ball t.center (t.radius / 4) := by
    intro t; simp only [shellHole, ringGeometry]; congr 1; ring
  have hdisk : ∀ t : Shell, enlargedDisk ringGeometry t = Metric.ball t.center (4 * t.radius) := fun t => rfl
  let F : ℕ → Fin S₁.card → X → ℝ≥0∞ := fun j i =>
    if h : ∃ f, RingDensity (A j) (ψ j) (D j) (b j) (s i).center (s i).radius f then h.choose else 0
  refine ⟨fun j => chargeDensity N fun i x => ENNReal.ofReal (s i).radius * F j i x, ?_⟩
  filter_upwards [hall] with j hj
  have hF : ∀ i, RingDensity (A j) (ψ j) (D j) (b j) (s i).center (s i).radius (F j i) := by
    intro i; simp only [F, dite_eq_left (hj i)]; exact (hj i).choose_spec
  have hr : ∀ i, 0 < (s i).radius := fun i => (hS _ (hsS i)).2.1
  have hre : ∀ i, (s i).radius ≤ e := fun i => (hS _ (hsS i)).2.2.1
  have hl : ∀ i, (N : ℤ) ≤ (s i).label ∧ (s i).label ≤ 2 * N := fun i => Finset.mem_Icc.1 (hS _ (hsS i)).1
  have hcU : ∀ x ∈ U, β * N ≤
      ((Finset.univ.filter fun i => x ∈ Metric.ball (s i).center ((s i).radius / 4)).card : ℝ) := by
    intro x hx
    refine (hcov x (hUK hx)).trans (le_of_eq ?_)
    rw [hcard (fun t => x ∈ Metric.ball t.center (t.radius / 4))]
    congr 2; ext t
    simp only [S₁, Finset.mem_filter, hhole]
    exact ⟨fun h => ⟨⟨h.1, x, hx, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hCe : ∀ d : ℝ, 2 * β * d - C * e ≤ 2 * β * d - 16 * β * e := by
    intro d; nlinarith [sq_nonneg (M : ℝ)]
  have piece : ∀ γ : Curve X, range γ ⊆ D j → range (ψ j ∘ γ) ⊆ U →
      ENNReal.ofReal (2 * β * dist (ψ j (γ ⟨0, by norm_num⟩)) (ψ j (γ ⟨1, by norm_num⟩)) - C * e) ≤
        lineIntegral (chargeDensity N fun i x => ENNReal.ofReal (s i).radius * F j i x) γ := fun γ h1 h2 =>
    (ENNReal.ofReal_le_ofReal (hCe _)).trans (piece_charge hN hβ.le he0.le hr hre hF hcU γ h1 h2)
  have pseg : ∀ γ : Curve X, range γ ⊆ D j → range (ψ j ∘ γ) ⊆ U → ∀ t₁ t₂ : Time, t₁ ≤ t₂ →
      ENNReal.ofReal (2 * β * dist (ψ j (γ t₁)) (ψ j (γ t₂)) - C * e) ≤
        lineIntegral (chargeDensity N fun i x => ENNReal.ofReal (s i).radius * F j i x) (γ.comp (seg t₁ t₂)) := by
    intro γ h1 h2 t₁ t₂ h
    have := piece (γ.comp (seg t₁ t₂)) (by rintro _ ⟨t, rfl⟩; exact h1 ⟨_, rfl⟩)
      (by rintro _ ⟨t, rfl⟩; exact h2 ⟨_, rfl⟩)
    simpa only [ContinuousMap.comp_apply, seg_zero h, seg_one h] using this
  refine ⟨?_, ?_, ?_, fun γ h1 h2 => ⟨?_, fun n t ht => ?_⟩⟩
  · exact (Finset.measurable_fun_sum _ fun i _ => (hF i).meas.const_mul _).const_mul _
  · intro x hx
    simp [chargeDensity, (hF _).chart x hx]
  · have hVb : Bornology.IsBounded (enlargement U (C * e)) := by
      obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : ℂ)
      refine Metric.isBounded_closedBall.subset (?_ : _ ⊆ Metric.closedBall (0 : ℂ) (R + C * e))
      intro w hw
      obtain ⟨u, hu, hw⟩ := mem_iUnion₂.1 hw
      have h3 := Metric.mem_closedBall.1 (hR hu)
      have h4 := Metric.mem_ball.1 hw
      exact Metric.mem_closedBall.2 ((dist_triangle w u 0).trans (by linarith))
    have hVo : IsOpen (enlargement U (C * e)) := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    refine (cover_energy (hb j) hVo.measurableSet hVb.measure_lt_top.ne hN hr hl hF (M := M) ?_ ?_).trans ?_
    · intro i w hw
      obtain ⟨u, hu, hu'⟩ := (Finset.mem_filter.1 (hsm i)).2
      rw [hhole] at hu'
      refine mem_iUnion₂.2 ⟨u, hu, Metric.mem_ball.2 ?_⟩
      have h3 := Metric.mem_ball.1 hw
      have h4 := Metric.mem_ball.1 hu'
      have h5 := dist_triangle_right w u (s i).center
      have h6 : 5 * e ≤ C * e := by gcongr; rw [hC]; nlinarith [sq_nonneg (M : ℝ)]
      linarith [hr i, hre i]
    · intro i w
      have h7 := hcard (fun t => t.label = i ∧ w ∈ Metric.ball t.center (4 * t.radius))
      refine (le_of_eq (by convert h7)).trans ((Finset.card_le_card (t := S.filter fun t : Shell => t.label = i ∧
        w ∈ enlargedDisk ringGeometry t) fun t ht => ?_).trans (hov i w))
      simp only [S₁, Finset.mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
    · gcongr; rw [hC]; linarith
  · -- the diameter is attained
    have hc : IsCompact (range (ψ j ∘ γ)) := isCompact_range ((ψ j).continuous.comp γ.continuous)
    have hne : (range (ψ j ∘ γ)).Nonempty := range_nonempty _
    obtain ⟨p, hp, hmax⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne) (continuous_dist.continuousOn)
    obtain ⟨⟨t₁, h3⟩, ⟨t₂, h4⟩⟩ := hp
    have hdiam : projectedDiameter (ψ j) γ ≤ dist (ψ j (γ t₁)) (ψ j (γ t₂)) := by
      refine Metric.diam_le_of_forall_dist_le dist_nonneg fun v hv w hw => ?_
      have := hmax (show (v, w) ∈ _ from ⟨hv, hw⟩)
      simpa only [Function.comp_apply, mem_ofPred_eq, ← h3, ← h4] using this
    have hle : ∀ t₁ t₂ : Time, t₁ ≤ t₂ → projectedDiameter (ψ j) γ ≤ dist (ψ j (γ t₁)) (ψ j (γ t₂)) →
        ENNReal.ofReal (2 * β * projectedDiameter (ψ j) γ - C * e) ≤
          lineIntegral (chargeDensity N fun i x => ENNReal.ofReal (s i).radius * F j i x) γ := by
      intro t₁ t₂ h hd
      refine (ENNReal.ofReal_le_ofReal ?_).trans ((pseg γ h1 h2 t₁ t₂ h).trans
        (lineIntegral_comp_le γ _ _ (Or.inl (seg_mono h))))
      gcongr
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ t₂ h hdiam
    · exact hle t₂ t₁ h (by rwa [dist_comm])
  · refine le_trans ?_ (sum_pieces_le γ _ n t ht)
    calc _ = ENNReal.ofReal (∑ i : Fin n, (2 * β * dist (ψ j (γ (t i.castSucc))) (ψ j (γ (t i.succ))) - C * e)) := by
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [partitionAdvance]; ring
      _ ≤ ∑ i : Fin n, ENNReal.ofReal (2 * β * dist (ψ j (γ (t i.castSucc))) (ψ j (γ (t i.succ))) - C * e) :=
          ofReal_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => pseg γ h1 h2 _ _ (ht (Fin.castSucc_lt_succ)).le

end
end CriticalFK.P557
