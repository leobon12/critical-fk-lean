import CriticalFK.P1949Limit

/-! P1949: the source is fair and independent in the limit law. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1949
open I01 P1768

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i])

/-- One disk of a large size: the test with the source and the test with the slot. -/
theorem fair_close (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) (ε : ℝ) {η δ : ℝ} (hη : 0 ≤ η)
    (hδ : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ L M : Ring,
      (∀ k, ‖L k‖ ≤ 1) → (∀ k, ‖M k‖ ≤ 1) → |x - y| ≤ δ → (∀ k, ‖L k - M k‖ ≤ δ) → |F (x,L) - F (y,M)| ≤ η)
    {p : ℕ} (hp : 0 < p) (hpd : 2 * Real.pi / p ≤ δ) (D : S03.Disk p) {s : Seeds} (hs : Fair s) (Ψ : DiskReading) (u) (P unit : ℝ) (r : BlockParameter) :
    |fairTest F g ε (r,diskFreshTree D s P unit,Ψ u (⟨p,D⟩,s)) - slotTest F g ε r p (sourceSlot D s) (diskView Ψ u P unit D s)| ≤ 2 * η * ‖g‖ := by
  obtain ⟨e1,e2,e3,e4,-⟩ := view_close hp hs Ψ u P unit (D := D)
  have hN : (0:ℝ) < p := by exact_mod_cast hp
  have hd1 : 1 / (p:ℝ) ≤ δ := le_trans (by gcongr; linarith [Real.pi_gt_three]) hpd
  set T := diskFreshTree D s P unit
  set V := diskView Ψ u P unit D s with hV
  have hsrc : srcN (T []) ∈ Icc (0:ℝ) 1 := by
    obtain ⟨v,key,h1,h2,-⟩ := fresh_root hp D s P unit
    rw [show T [] = .inr v from h1]
    change v.2.2.2.1 ∈ _
    rw [h2]; exact Ico_subset_Icc_self (hs _)
  have hslot : (sourceSlot D s : ℝ) / p ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hN).2 (by exact_mod_cast e2.le)⟩
  have a1 : |F (srcN (T []),labN (T [])) - F ((sourceSlot D s : ℝ) / p,labN (V.1 []))| ≤ η :=
    hδ _ hsrc _ hslot _ _ (labN_norm _) (labN_norm _) (e3.trans hd1) fun k => (e4 k).trans hpd
  have a2 : |∫ v, F (v,labN (T [])) ∂seedLaw - (1 / p : ℝ) * ∑ l ∈ Finset.range p, F ((l:ℝ) / p,labN (V.1 []))| ≤ η := by
    rw [← slot_average hp fun l => F ((l:ℝ) / p,labN (V.1 []))]
    have m1 : Integrable (fun v => F (v,labN (T []))) seedLaw := Integrable.of_bound
      (F.continuous.comp (by fun_prop : Continuous fun v : ℝ => (v,labN (T [])))).measurable.aestronglyMeasurable ‖F‖ (ae_of_all _ fun v => F.norm_coe_le_norm _)
    have m2 : Integrable (fun v : ℝ => F ((⌊v * p⌋₊ : ℝ) / p,labN (V.1 []))) seedLaw := Integrable.of_bound
      ((measurable_of_countable fun l : ℕ => F ((l:ℝ) / p,labN (V.1 []))).comp (Nat.measurable_floor.comp (measurable_id.mul_const _))).aestronglyMeasurable
      ‖F‖ (ae_of_all _ fun v => F.norm_coe_le_norm _)
    rw [← integral_sub m1 m2]
    have := norm_integral_le_of_norm_le_const (μ := seedLaw) (C := η)
      (f := fun v => F (v,labN (T [])) - F ((⌊v * p⌋₊ : ℝ) / p,labN (V.1 []))) (by
        filter_upwards [seed_ae] with v hv
        have h1 := spot_close hp hv
        rw [P1311.spot_floor hv] at h1
        have h2 : ((⌊v * p⌋₊ : ℝ)) / p ∈ Icc (0:ℝ) 1 :=
          ⟨by positivity,(div_le_one hN).2 ((Nat.floor_le (mul_nonneg hv.1 hN.le)).trans (by nlinarith [hv.2]))⟩
        exact hδ _ (Ico_subset_Icc_self hv) _ h2 _ _ (labN_norm _) (labN_norm _) (h1.trans hd1) fun k => (e4 k).trans hpd)
    simpa using this
  have e0 : durN (V.1 []) = durN (T []) := dur_view Ψ u P unit D s
  unfold fairTest slotTest bigR
  rw [ite_eq_right hp.ne']
  dsimp only
  rw [e0]
  rw [← e1, show Ψ u (⟨p,D⟩,s) = V.2 from rfl, ← sub_mul]
  refine prod_le ?_ (weight_le g ε _ _)
  have : ∀ A B C D : ℝ, |A - B| ≤ η → |C - D| ≤ η → |A - C - (B - D)| ≤ 2 * η := fun A B C D h1 h2 => by
    rw [show A - C - (B - D) = (A - B) - (C - D) by ring]
    exact (abs_sub _ _).trans (by linarith)
  exact this _ _ _ _ a1 a2

/-- A disk whose size row exceeds ε has more than ε P edges. -/
theorem size_large {a : BlockAtom c b} (ha : (a.2 (theDisk h)).1 = (a.1.2 (theRow h)).toNat) {ε P : ℝ} (hP : 0 < P)
    (hx : ε < (blockParameter a P).1 0) : ε * P ≤ (a.2 (theDisk h)).1 := by
  rw [param_first h, lt_div_iff₀ hP] at hx
  have h1 := Int.self_le_toNat (a.1.2 (theRow h))
  rw [← ha] at h1
  exact hx.le.trans (by exact_mod_cast h1)

theorem mean_le {Q : ℝ} {G : BlockAtom c b → Seeds → ℝ} {C : ℝ}
    (hG : ∀ᵐ a ∂referenceBlockLaw c b Q, ∀ᵐ s ∂seedsLaw, |G a s| ≤ C) : |∫ a, ∫ s, G a s ∂seedsLaw ∂referenceBlockLaw c b Q| ≤ C := by
  have := P1298.blockLaw_probability c b Q
  have := norm_integral_le_of_norm_le_const (μ := referenceBlockLaw c b Q) (C := C) (f := fun a => ∫ s, G a s ∂seedsLaw) (by
    filter_upwards [hG] with a ha
    simpa using norm_integral_le_of_norm_le_const (μ := seedsLaw) (C := C) (f := G a) ha)
  simpa using this

variable {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u))
include hm in
theorem fair_small (hΨ : Rootless Ψ) (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℝ, ∀ Q ≥ N, ∀ u, |refMean h Ψ u Q (fairTest F g ε)| ≤ η := by
  set η' := η / (2 * (‖g‖ + 1)) with hη'
  have h0 : 0 < η' := by positivity
  obtain ⟨δ,hδ,hF⟩ := uniform_test F h0
  refine ⟨2 * Real.pi / (δ * ε),fun Q hQ u => ?_⟩
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have := P1298.blockLaw_probability c b Q
  have hz := zero_mean (c := c) (b := b) hm hΨ u Q Q (pairAreaUnit Q) (theDisk h) (Φ := fun q n k v => slotTest F g ε (paramAt Q q) n k v)
    (fun q n k => slotTest_measurable F g ε _ n k) (fun q n k v => slotTest_le F g ε _ n k v)
    (fun q n k v h => slotTest_zero hε _ n k v h) fun q n v => slotTest_sum F g ε _ n v
  have mG : ∀ a : BlockAtom c b, Measurable fun s => fairTest F g ε (blockParameter a Q,diskFreshTree (a.2 (theDisk h)).2 s Q (pairAreaUnit Q),Ψ u (a.2 (theDisk h),s)) :=
    fun a => (fairTest_continuous F g ε).measurable.comp (measurable_const.prodMk ((P551.diskFreshTree_measurable P967.fan_borel _ Q _).prodMk ((hm u).comp measurable_prodMk_left)))
  have mS : ∀ a : BlockAtom c b, Measurable fun s => slotTest F g ε (blockParameter a Q) (a.2 (theDisk h)).1 (sourceSlot (a.2 (theDisk h)).2 s) (diskView Ψ u Q (pairAreaUnit Q) (a.2 (theDisk h)).2 s) :=
    fun a => countable_param (fun k => slotTest_measurable F g ε _ _ k) (slot_measurable _) (view_measurable hm u Q _ _)
  have hS : ∫ a : BlockAtom c b, ∫ s, slotTest F g ε (blockParameter a Q) (a.2 (theDisk h)).1 (sourceSlot (a.2 (theDisk h)).2 s) (diskView Ψ u Q (pairAreaUnit Q) (a.2 (theDisk h)).2 s) ∂seedsLaw ∂referenceBlockLaw c b Q = 0 := by
    rw [← hz]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    split_ifs with hp
    · rfl
    · have : (a.2 (theDisk h)).1 = 0 := by omega
      simp [slotTest, this]
  have hi : ∀ f : BlockAtom c b → Seeds → ℝ, (∀ a s, |f a s| ≤ 2 * ‖F‖ * ‖g‖) → Integrable (fun a => ∫ s, f a s ∂seedsLaw) (referenceBlockLaw c b Q) := fun f hf =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (2 * ‖F‖ * ‖g‖) (ae_of_all _ fun a => by
      simpa using norm_integral_le_of_norm_le_const (μ := seedsLaw) (f := f a) (C := 2 * ‖F‖ * ‖g‖) (ae_of_all _ (hf a)))
  have e : refMean h Ψ u Q (fairTest F g ε) = ∫ a : BlockAtom c b, ∫ s, (fairTest F g ε (blockParameter a Q,diskFreshTree (a.2 (theDisk h)).2 s Q (pairAreaUnit Q),Ψ u (a.2 (theDisk h),s)) -
      slotTest F g ε (blockParameter a Q) (a.2 (theDisk h)).1 (sourceSlot (a.2 (theDisk h)).2 s) (diskView Ψ u Q (pairAreaUnit Q) (a.2 (theDisk h)).2 s)) ∂seedsLaw ∂referenceBlockLaw c b Q := by
    unfold refMean
    rw [← sub_zero (∫ a, _ ∂_), ← hS, ← integral_sub (hi _ fun a s => fairTest_le F g ε _) (hi _ fun a s => slotTest_le F g ε _ _ _ _)]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    exact (integral_sub (Integrable.of_bound (mG a).aestronglyMeasurable _ (ae_of_all _ fun s => fairTest_le F g ε _))
      (Integrable.of_bound (mS a).aestronglyMeasurable _ (ae_of_all _ fun s => slotTest_le F g ε _ _ _ _))).symm
  rw [e]
  refine mean_le ?_
  filter_upwards [size_ae h Q] with a ha
  filter_upwards [seeds_fair] with s hs
  by_cases hx : (blockParameter a Q).1 0 ≤ ε
  · have h1 : ∀ v, fairTest F g ε (blockParameter a Q,v) = 0 := fun v => by unfold fairTest bigR; dsimp only; rw [cut_zero hε ((min_le_left _ _).trans hx)]; ring
    have h2 : ∀ p k v, slotTest F g ε (blockParameter a Q) p k v = 0 := fun p k v => by unfold slotTest; rw [cut_zero hε ((min_le_left _ _).trans hx)]; simp
    rw [h1, h2, sub_zero, abs_zero]; exact hη.le
  · have h1 := size_large h ha hQ0 (not_le.1 hx)
    have h2 : 2 * Real.pi / δ ≤ ε * Q := by
      have := mul_le_mul_of_nonneg_left hQ hε.le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h3 : (0:ℝ) < (a.2 (theDisk h)).1 := lt_of_lt_of_le (by positivity) h1
    have h4 : 2 * Real.pi / (a.2 (theDisk h)).1 ≤ δ := by
      rw [div_le_iff₀ h3, ← div_le_iff₀' hδ]; exact h2.trans h1
    refine (fair_close F g ε h0.le hF (by exact_mod_cast h3) h4 (a.2 (theDisk h)).2 hs Ψ u Q _ _).trans ?_
    rw [hη']
    have : ‖g‖ ≤ ‖g‖ + 1 := by linarith
    calc _ ≤ 2 * (η / (2 * (‖g‖ + 1))) * (‖g‖ + 1) := by gcongr
      _ = η := by field_simp

section Limit
variable {ρ : Measure (BlockParameter × BlockPayload)} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)}
  (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)
include hm hP hw h

theorem fair_limit (hΨ : Rootless Ψ) (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, fairTest F g ε (reading x) ∂ρ = 0 :=
  limit_zero h hm hP hw (fairTest_continuous F g ε) (fairTest_le F g ε) fun _ hη => fair_small h hm hΨ F g hε hη
end Limit

end CriticalFK.P1949
