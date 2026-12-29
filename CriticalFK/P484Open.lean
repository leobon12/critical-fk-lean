import CriticalFK.S48DefsNear

/-! P484: every condition of nearness is open in the placement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

section
variable {K : Type*} [TopologicalSpace K]

theorem isOpen_close (ε : ℝ) (A : Set ℂ) (view : ℂ → ℂ) :
    IsOpen {z : ST3.Sphere | ∃ u ∈ A, dist z (OnePoint.some (view u)) < ε} := by
  have e : {z : ST3.Sphere | ∃ u ∈ A, dist z (OnePoint.some (view u)) < ε} =
      ⋃ u ∈ A, Metric.ball (OnePoint.some (view u)) ε := by
    ext z; simp [Metric.mem_ball]
  rw [e]
  exact isOpen_biUnion fun u _ => Metric.isOpen_ball

theorem isOpen_inside (ε : ℝ) (𝒦 : Set (Set ℂ)) {C : Set K} (hC : IsCompact C) :
    IsOpen {q : C(K, ST3.Sphere) | InsideOne ε 𝒦 (q '' C)} := by
  have e : {q : C(K, ST3.Sphere) | InsideOne ε 𝒦 (q '' C)} =
      ⋃ A ∈ 𝒦, {q : C(K, ST3.Sphere) | MapsTo q C {z : ST3.Sphere | ∃ u ∈ A, dist z (OnePoint.some (id u)) < ε}} := by
    ext q; simp [InsideOne, MapsTo]
  rw [e]
  exact isOpen_biUnion fun A _ => ContinuousMap.isOpen_setOfPred_mapsTo hC (isOpen_close ε A id)

theorem isOpen_small [LocallyCompactSpace K] (ε : ℝ) {C : Set K} (hC : IsCompact C) :
    IsOpen {q : C(K, ST3.Sphere) | ∀ z ∈ C, ∀ z' ∈ C, dist (q z) (q z') < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have h : ∀ᶠ q' : C(K, ST3.Sphere) in 𝓝 q, ∀ w ∈ C ×ˢ C, dist (q' w.1) (q' w.2) < ε := by
    refine (hC.prod hC).eventually_forall_of_forall_eventually fun w hw => ?_
    have hc : Continuous fun r : C(K, ST3.Sphere) × (K × K) => dist (r.1 r.2.1) (r.1 r.2.2) := by fun_prop
    exact hc.continuousAt.eventually_lt_const (hq _ hw.1 _ hw.2)
  filter_upwards [h] with q' h' z hz z' hz' using h' (z, z') ⟨hz, hz'⟩

theorem isOpen_cells (ε : ℝ) (view : ℂ → ℂ) {ι : Type*} [Finite ι] {C : ι → Set K} (hC : ∀ a, IsCompact (C a)) :
    IsOpen {q : C(K, ST3.Sphere) | ∀ a, ∀ z ∈ q '' C a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1,
      dist z (OnePoint.some (view u)) < ε} := by
  have e : {q : C(K, ST3.Sphere) | ∀ a, ∀ z ∈ q '' C a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1,
      dist z (OnePoint.some (view u)) < ε} = ⋂ a, {q : C(K, ST3.Sphere) | MapsTo q (C a) {z : ST3.Sphere |
        ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (view u)) < ε}} := by
    ext q; simp [MapsTo]
  rw [e]
  exact isOpen_iInter_of_finite fun a => ContinuousMap.isOpen_setOfPred_mapsTo (hC a) (isOpen_close ε _ view)

instance finite_dart {k : ℕ} (D : S03.Disk k) : Finite (S03.DiskDart D) := by
  cases D with
  | inl u => exact inferInstanceAs (Finite (Fin 0))
  | inr T => exact inferInstanceAs (Finite (ST1.Dart T.1))

variable {Ω : Type} [MeasurableSpace Ω]

/-- The jumps which are matched are finite in number, because they are sent injectively into a list. -/
theorem finite_dom {ι β : Type*} {l : List β} {m : ι → ℕ} (hm : Function.Injective m)
    (h : ∀ n, ∃ p, l[m n]? = some p) : Finite ι := by
  refine Finite.of_injective (fun n => (⟨m n, ?_⟩ : Fin l.length)) fun a b hab => hm (by simpa using hab)
  obtain ⟨p, hp⟩ := h n
  exact (List.getElem?_eq_some_iff.1 hp).1

theorem isOpen_tree (T : TreeSpace Ω) (ε : ℝ) : ∀ (d : ℕ) (x : FDisk) (C : S03.DiskDart x.1.2 → Set K)
    (_ : ∀ a, IsCompact (C a)) (ω : Ω) (view : ℂ → ℂ),
    IsOpen {q : C(K, ST3.Sphere) | TreeNear T ε d x (fun a => q '' C a) ω view}
  | 0, x, C, hC, ω, view => by
      simp only [TreeNear]
      exact isOpen_const.inter (isOpen_cells ε view hC)
  | d + 1, x, C, hC, ω, view => by
      rw [isOpen_iff_mem_nhds]
      intro q hq
      obtain ⟨⟨h1, h2⟩, b, w, l, h3, h4, m, h5, h6, h7, h8⟩ := hq
      have hf := finite_dom h5 fun n => (h8 n).imp fun p hp => hp.1
      choose p hp hsize h9 using h8
      have a1 := (isOpen_cells ε view hC).mem_nhds h2
      have a2 : ∀ᶠ q' : C(K, ST3.Sphere) in 𝓝 q, ∀ n, TreeNear T ε d ((p n).filling, childTape x.2 (m n))
          (fun a => q' '' C ((p n).dart a)) (T.shift n.val ω) (view ∘ T.map ω n.val) :=
        eventually_all.2 fun n => (isOpen_tree T ε d ((p n).filling, childTape x.2 (m n))
          (fun a => C ((p n).dart a)) (fun a => hC _) (T.shift n.val ω) (view ∘ T.map ω n.val)).mem_nhds (h9 n)
      filter_upwards [a1, a2] with q' b1 b2
      exact ⟨⟨h1, b1⟩, b, w, l, h3, h4, m, h5, h6, h7, fun n => ⟨p n, hp n, hsize n, b2 n⟩⟩

end

/-! ### The closed side of the seam lies in the closed disc -/

theorem isPreconnected_outer : IsPreconnected (closedDiscᶜ : Set ST3.Sphere) := by
  have h1 : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
    have : {z : ℂ | 1 < ‖z‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi 1 ×ˢ univ) := by
      ext z
      simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioi, mem_univ, and_true, Prod.exists]
      refine ⟨fun h => ⟨‖z‖, z.arg, h, Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
      rintro ⟨r, t, hr, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hr
    rw [this]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
  have h2 : IsPreconnected ((OnePoint.some : ℂ → ST3.Sphere) '' {z : ℂ | 1 < ‖z‖}) :=
    h1.image _ OnePoint.continuous_coe.continuousOn
  have h3 : OnePoint.infty ∈ closure ((OnePoint.some : ℂ → ST3.Sphere) '' {z : ℂ | 1 < ‖z‖}) := by
    have ht : Tendsto (fun n : ℕ => (OnePoint.some ((n : ℂ) + 2) : ST3.Sphere)) atTop (𝓝 OnePoint.infty) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun n : ℕ => ‖(n : ℂ) + 2‖) = fun n : ℕ => (n : ℝ) + 2 := by
        funext n
        have : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      rw [this]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine mem_closure_of_tendsto ht (.of_forall fun n => ⟨_, ?_, rfl⟩)
    have : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [mem_ofPred_eq, this, Complex.norm_natCast]; push_cast
    have := n.cast_nonneg (α := ℝ); linarith
  have e : (closedDiscᶜ : Set ST3.Sphere) = insert OnePoint.infty ((OnePoint.some : ℂ → ST3.Sphere) '' {z : ℂ | 1 < ‖z‖}) := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [closedDisc]
    | coe z => simp [closedDisc, not_le]
  rw [e]
  exact h2.subset_closure (subset_insert _ _) (insert_subset h3 subset_closure)

theorem isCompact_closedDisc : IsCompact closedDisc :=
  (isCompact_closedBall _ _).image OnePoint.continuous_coe

/-- The component of the point at infinity outside of the unit circle. -/
theorem outer_component : connectedComponentIn
    ((OnePoint.some '' Metric.sphere (0 : ℂ) 1)ᶜ : Set ST3.Sphere) OnePoint.infty = closedDiscᶜ := by
  have hs : (OnePoint.some '' Metric.sphere (0 : ℂ) 1 : Set ST3.Sphere) ⊆ closedDisc :=
    image_mono Metric.sphere_subset_closedBall
  have hi : (OnePoint.infty : ST3.Sphere) ∈ (closedDiscᶜ : Set ST3.Sphere) := by simp [closedDisc]
  apply Subset.antisymm
  · have h1 : IsPreconnected (connectedComponentIn
      ((OnePoint.some '' Metric.sphere (0 : ℂ) 1)ᶜ : Set ST3.Sphere) OnePoint.infty) := isPreconnected_connectedComponentIn
    refine h1.subset_left_of_subset_union (u := closedDiscᶜ) (v := OnePoint.some '' Metric.ball (0 : ℂ) 1)
      isCompact_closedDisc.isClosed.isOpen_compl (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball) ?_ ?_
      ⟨_, mem_connectedComponentIn (compl_subset_compl.2 hs hi), hi⟩
    · exact (disjoint_compl_left_iff_subset.2 (image_mono Metric.ball_subset_closedBall))
    · refine (connectedComponentIn_subset _ _).trans fun z hz => ?_
      by_cases h : z ∈ closedDisc
      · obtain ⟨u, hu, rfl⟩ := h
        refine .inr ⟨u, ?_, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        rw [mem_closedBall_zero_iff] at hu
        refine lt_of_le_of_ne hu fun h => hz ⟨u, by simpa using h, rfl⟩
      · exact .inl h
  · exact isPreconnected_outer.subset_connectedComponentIn hi (compl_subset_compl.2 hs)

/-- In every frame the closed side of the seam is what lies in the closed unit disc. -/
theorem side_iff {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} (φ : Cap J ≃ₜ ST3.Sphere)
    (h1 : φ '' ST1.interfaceTrace (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2 (capLoop J) = OnePoint.some '' Metric.sphere (0 : ℂ) 1)
    (h2 : φ (redPoint J) = OnePoint.infty) (z : Cap J) : φ z ∈ closedDisc ↔ z ∈ capSide J := by
  have hr : redPoint J ∈ (ST1.interfaceTrace (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2 (capLoop J))ᶜ := fun h => by
    have := h1 ▸ mem_image_of_mem φ h
    rw [h2] at this
    simp at this
  have h := φ.image_connectedComponentIn hr
  rw [image_compl_eq φ.bijective, h1, h2, outer_component] at h
  have e : z ∈ connectedComponentIn (ST1.interfaceTrace (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2 (capLoop J))ᶜ (redPoint J) ↔ φ z ∈ closedDiscᶜ := by
    rw [← h, φ.injective.mem_set_image]
  rw [capSide, mem_compl_iff, e, mem_compl_iff, not_not]

theorem isClosed_side {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} (φ : Cap J ≃ₜ ST3.Sphere)
    (h1 : φ '' ST1.interfaceTrace (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2 (capLoop J) = OnePoint.some '' Metric.sphere (0 : ℂ) 1)
    (h2 : φ (redPoint J) = OnePoint.infty) : IsClosed (capSide J) := by
  have : capSide J = φ ⁻¹' closedDisc := by ext z; exact (side_iff φ h1 h2 z).symm
  rw [this]; exact isCompact_closedDisc.isClosed.preimage φ.continuous

end CriticalFK.P484
