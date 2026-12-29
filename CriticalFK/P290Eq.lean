import CriticalFK.P290Q6a
import CriticalFK.P290Cmp2

/-! P290, 40: the constant `K` of the cut at the critical value, and the equality of all tests. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per lim2)
open MoT.S13V (PieceOn sumOf)

theorem hatW_le (x : ℝ) : hatW.fn x ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total x 2 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem lapB_zero {γ : ℝ} (M : NSet γ) (s : Side) (C : Chain (Bead γ)) : lapB M s zeroT C = 1 := by
  have e : posSum (lenB M s) (fun q => ENNReal.ofReal (zeroT.fn (q.1.toReal, stateB M q.2))) C = 0 := by
    induction C using Quotient.inductionOn with
    | h r =>
      show ∑' n, _ = _
      refine ENNReal.tsum_eq_zero.2 fun n => ?_
      cases r n with
      | none => rfl
      | some p => show ENNReal.ofReal 0 = 0; simp
  unfold lapB; rw [e]; simp

/-- What the critical disk has almost surely. -/
structure Lc (M : NSet 2) (p : Cut) : Prop where
  lv : Lv M p
  fin : ∀ s, sumOf (perB M) (Cut.side 2 s p) < ⊤

section
variable {M : NSet 2}

theorem big_fin {γ : ℝ} {M : NSet γ} {R : RawChain HField} (H : AllIn M R) (hf : sumOf (perB M) (plainBeads γ R) < ⊤) {c : ℝ} (hc : 0 < c) :
    {m | m ∈ occ R ∧ c ≤ (per γ (fieldAt R m)).toReal}.Finite := by
  rw [sum_per H] at hf
  refine (ENNReal.finite_const_le_of_tsum_ne_top hf.ne (ε := ENNReal.ofReal c) (ENNReal.ofReal_pos.2 hc).ne').subset fun m hm => ?_
  show ENNReal.ofReal c ≤ (if m ∈ occ R then per γ (fieldAt R m) else 0)
  rw [ite_eq_left hm.1]
  have h := (M.reg _ (occ_field H hm.1)).2
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_lt_top.2 ⟨(h _).2, (h _).2⟩).ne).2 hm.2

/-- One functional of a critical disk under small shifts of the test. -/
theorem Lc.lap {p : Cut} (H : Lc M p) (s t : Side) (g : BeadTest) {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (h : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => lapB M t (upT g (η n) (hη n)) (Cut.side 2 s p)) atTop (𝓝 (lapB M t g (Cut.side 2 s p))) ∧
      Tendsto (fun n => lapB M t (dnT g (η n) (hη n)) (Cut.side 2 s p)) atTop (𝓝 (lapB M t g (Cut.side 2 s p))) := by
  obtain ⟨d, hd, -, e⟩ := exists_pl H.lv.out.good 2 s
  have e : Cut.side 2 s p = plainBeads 2 d.out := e
  have h1 := H.lv.good s
  have h2 := H.fin s
  rw [show p.side 2 s = plainBeads 2 d.out from e] at h1
  rw [e] at h2 ⊢
  have HA := (allIn_iff _).2 h1
  simp only [lapB_eq HA]
  obtain ⟨a, b⟩ := lap_sh HA t g (big_fin HA h2 g.cut_pos) hη h
  exact ⟨ENNReal.tendsto_ofReal a, ENNReal.tendsto_ofReal b⟩

/-- The integral over the critical disk. -/
def J₂ (M : NSet 2) (φ χ : Window1) (g g' : BeadTest) : ℝ≥0∞ := ∫⁻ p, uB M φ χ g g' p ∂(beadLaw 2 2).prod (trunkLaw 2)

theorem uB_le_zero {γ : ℝ} (M : NSet γ) (φ χ : Window1) (g g' : BeadTest) (p : Cut) : uB M φ χ g g' p ≤ uB M φ χ zeroT zeroT p := by
  unfold uB winB
  rw [lapB_zero, lapB_zero]
  exact mul_le_mul' (mul_le_mul' le_rfl (lapB_le _ _ _)) (mul_le_mul' le_rfl (lapB_le _ _ _))

/-- **The integrals of the moved tests converge.** -/
theorem J₂_shift (H : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Lc M p) (φ χ : Window1) (hf : J₂ M φ χ zeroT zeroT ≠ ⊤) (g g' : BeadTest) {η : ℕ → ℝ}
    (hη : ∀ n, 0 ≤ η n) (h : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => J₂ M φ χ (upT g (η n) (hη n)) (upT g' (η n) (hη n))) atTop (𝓝 (J₂ M φ χ g g')) ∧
      Tendsto (fun n => J₂ M φ χ (dnT g (η n) (hη n)) (dnT g' (η n) (hη n))) atTop (𝓝 (J₂ M φ χ g g')) := by
  have key : ∀ G G' : ℕ → BeadTest, (∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Tendsto (fun n => lapB M .right (G n) (Cut.side 2 .left p)) atTop (𝓝 (lapB M .right g (Cut.side 2 .left p))) ∧
      Tendsto (fun n => lapB M .left (G' n) (Cut.side 2 .right p)) atTop (𝓝 (lapB M .left g' (Cut.side 2 .right p)))) →
      Tendsto (fun n => J₂ M φ χ (G n) (G' n)) atTop (𝓝 (J₂ M φ χ g g')) := fun G G' hG => by
    refine tendsto_lintegral_of_dominated_convergence' (uB M φ χ zeroT zeroT) (fun n => aem_uB P285.near_two φ χ _ _) (fun n => ae_of_all _ fun p => uB_le_zero _ _ _ _ _ _) hf ?_
    filter_upwards [hG] with p hp
    unfold uB winB
    have fin : ∀ (s : Side) (g : BeadTest) (C : Chain (Bead 2)), lapB M s g C ≠ ⊤ := fun s g C => ((lapB_le s g C).trans_lt ENNReal.one_lt_top).ne
    refine ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hp.1 (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _ _ _)))
      (ENNReal.Tendsto.const_mul hp.2 (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _ _ _)))
  exact ⟨key _ _ (H.mono fun p hp => ⟨(hp.lap .left .right g hη h).1, (hp.lap .right .left g' hη h).1⟩),
    key _ _ (H.mono fun p hp => ⟨(hp.lap .left .right g hη h).2, (hp.lap .right .left g' hη h).2⟩)⟩

/-- The mass of the disks with both lengths in `(1,2)` is positive. -/
theorem J₂_pos (H : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Lc M p) : J₂ M hatW hatW zeroT zeroT ≠ 0 := by
  intro h0
  have := trunk_prob P285.near_two
  have h1 := (lintegral_eq_zero_iff' (aem_uB (M := M) P285.near_two hatW hatW zeroT zeroT)).1 h0
  let B : Set (ℝ × ℝ) := Ioo 1 2 ×ˢ Ioo 1 2
  have mB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have h2 : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), sideLens 2 p.1 ∉ B := by
    filter_upwards [h1, H] with p a b k
    have a : uB M hatW hatW zeroT zeroT p = 0 := a
    rw [b.lv.eq] at a
    have l0 : ∀ (t : Side) (r : RawChain HField), laplace 2 t zeroT r = 1 := fun t r => by
      unfold laplace
      rw [tsum_congr (g := fun _ => (0 : ℝ)) fun m => by cases r m <;> rfl]; simp
    unfold uR at a
    rw [l0, l0, mul_one, mul_one] at a
    exact absurd a (ENNReal.ofReal_pos.2 (mul_pos (hatW_pos _ k.1) (hatW_pos _ k.2))).ne'
  have mm : Measurable (sideLens 2) := P285.measurable_sideLens 2
  have h3 : (beadLaw 2 2).map (sideLens 2) B = 0 := by
    rw [Measure.map_apply mm mB]
    have h4 : ((beadLaw 2 2).prod (trunkLaw 2)) ((sideLens 2 ⁻¹' B) ×ˢ univ) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.1 h2)
      exact not_not.2 hp.1
    rwa [Measure.prod_prod, measure_univ, mul_one] at h4
  obtain ⟨d1, d2, -⟩ := P280.Q3_density_of _ bw2 2 P285.near_two
  rw [d1, withDensity_apply _ mB, setLIntegral_eq_zero_iff mB (show Measurable (beadDensity 2 2) from Measure.measurable_rnDeriv _ _)] at h3
  have h4 : ∀ᵐ p ∂volume.restrict quadrant, p ∉ B := by
    filter_upwards [h3, d2] with p a b hp
    exact b.1.ne' (a hp)
  have h5 : volume (B ∩ quadrant) = 0 := by
    rw [ae_iff] at h4
    simp only [not_not] at h4
    exact (Measure.restrict_apply mB).symm.trans h4
  have e : B ∩ quadrant = B := inter_eq_left.2 fun p hp => ⟨one_pos.trans hp.1.1, one_pos.trans hp.2.1⟩
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo] at h5
  norm_num at h5
end

/-- A subsequence of the family. -/
theorem Fam.sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve} {M : ∀ n, NSet (θ n)} {M₂ : NSet 2}
    (F : Fam P θ X Y M M₂) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Fam P (fun n => θ (ψ n)) (fun n => X (ψ n)) Y (fun n => M (ψ n)) M₂ where
  prob := F.prob
  below n := F.below _
  lim := F.lim.comp hψ.tendsto_atTop
  lawX n := F.lawX _
  lawY := F.lawY
  disks := F.disks.mono fun ω h => h.sub hψ.tendsto_atTop
  curves := F.curves.mono fun ω h q hq => by
    obtain ⟨s, G, h1, G', h2, h3⟩ := h q hq
    refine ⟨s, G, h1, fun n => G' (ψ n), hψ.tendsto_atTop.eventually h2, fun u hu y hy => ?_⟩
    obtain ⟨t, ht, h4⟩ := h3 u hu y hy
    exact ⟨t, ht, hψ.tendsto_atTop.eventually h4⟩
  full n := F.full _
  full₂ := F.full₂
  nice := F.nice

/-- Letting the error go to 0. -/
theorem le_of_err {x y K : ℝ≥0∞} (hK : K ≠ ⊤) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → x ≤ y + K * ENNReal.ofReal ε) : x ≤ y := by
  have t : Tendsto (fun n : ℕ => y + K * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (y + K * ENNReal.ofReal 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hK))
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at t
  exact ge_of_tendsto' t fun n => h _ (by positivity) (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- **The constant and the equality of the tests.** -/
theorem exists_const (I : Inp) (hc : Q5_curves) : ∃ (M : NSet 2) (K : ℝ≥0∞), (∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Lc M p) ∧ (∀ᵐ h ∂Bd 2, h ∈ M.N) ∧
    K ≠ ⊤ ∧ K ≠ 0 ∧ ∀ φ χ : Window1, (∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) → ∀ g g' : BeadTest, J₂ M φ χ g g' = K * Wd 2 φ.fn χ.fn g g' ∧ J₂ M φ χ g g' ≠ ⊤ := by
  let γ : ℕ → ℝ := fun n => 2 - 1 / 4 * (1 / ((n : ℝ) + 1))
  have h3 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hγ : ∀ n, NearBelow (γ n) := fun n => by
    have p1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have p2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨h3.trans_le (by show _ ≤ 2 - _; linarith), by show 2 - _ < _; linarith⟩
  have lim : Tendsto γ atTop (𝓝 2) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4) |>.const_sub 2
    rw [mul_zero, sub_zero] at this
    exact this
  obtain ⟨ms, hms, Ω, _, P, X, Y, M, M₂, F₀⟩ := exists_fam I.hL hγ lim hc
  choose κ₀ W₀ using fun n => exists_weld I.h1 (hγ (ms n))
  obtain ⟨K₀, hK₀, ev⟩ := const_bound I.hL I.hQ I.hC I.hCL I.hm I.h4
  obtain ⟨K, ψ, hψ, hK⟩ := CompactSpace.tendsto_subseq fun n => kap (γ (ms n)) * κ₀ n
  have F := F₀.sub hψ
  set θ : ℕ → ℝ := fun n => γ (ms (ψ n)) with hθ
  set κ : ℕ → ℝ≥0∞ := fun n => κ₀ (ψ n)
  have W : ∀ n, Weld (θ n) (κ n) := fun n => W₀ _
  have hK : Tendsto (fun n => kap (θ n) * κ n) atTop (𝓝 K) := hK
  have Kf : K ≠ ⊤ := ne_top_of_le_ne_top hK₀.ne (le_of_tendsto hK ((F.to_lim2.eventually ev).mono fun n hn => hn (F.below n) _ (W n)))
  have HL : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Lc M₂ p := by
    filter_upwards [F.lv₂ I, F.fin₂ I] with p a b using ⟨a, b⟩
  have fin : ∀ (φ χ : Window1) (g g' : BeadTest), J₂ M₂ φ χ g g' ≠ ⊤ := fun φ χ g g' => (F.int_sub I φ χ g g').choose_spec.2.2
  have eq : ∀ φ χ : Window1, (∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) → ∀ g g' : BeadTest, J₂ M₂ φ χ g g' = K * Wd 2 φ.fn χ.fn g g' := fun φ χ h1 g g' => by
    obtain ⟨C, hC, cmp⟩ := comp_chain I h1 g g'
    have cmp' : ∀ (η : ℝ) (hη : 0 < η), J₂ M₂ φ χ (upT g η hη.le) (upT g' η hη.le) ≤ K * Wd 2 φ.fn χ.fn g g' ∧
        K * Wd 2 φ.fn χ.fn g g' ≤ J₂ M₂ φ χ (dnT g η hη.le) (dnT g' η hη.le) := fun η hη => by
      have tW : Tendsto (fun n => kap (θ n) * κ n * Wd (θ n) φ.fn χ.fn g g') atTop (𝓝 (K * Wd 2 φ.fn χ.fn g g')) :=
        ENNReal.Tendsto.mul hK (Or.inr (Wd_fin I.hL I.hQ φ χ g g')) (Wd_tendsto I.hL I.hQ I.hC I.hCL (fun n => below_near (F.below n)) F.lim φ χ g g') (Or.inr Kf)
      have ev : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ n in atTop, _ := fun ε h0 h2 => (F.to_lim2.eventually (cmp η hη ε h0 h2)).mono fun n hn =>
        hn (F.below n) _ (F.full n) (F.lv I n) _ (W n)
      constructor
      · obtain ⟨ks, hks, t, -⟩ := F.int_sub I φ χ (upT g η hη.le) (upT g' η hη.le)
        exact le_of_err hC fun ε h0 h2 => le_of_tendsto_of_tendsto t ((tW.comp hks.tendsto_atTop).add_const _)
          ((hks.tendsto_atTop.eventually (ev ε h0 h2)).mono fun n hn => hn.2)
      · obtain ⟨ks, hks, t, -⟩ := F.int_sub I φ χ (dnT g η hη.le) (dnT g' η hη.le)
        exact le_of_err hC fun ε h0 h2 => le_of_tendsto_of_tendsto (tW.comp hks.tendsto_atTop) (t.add_const _)
          ((hks.tendsto_atTop.eventually (ev ε h0 h2)).mono fun n hn => hn.1)
    obtain ⟨t1, t2⟩ := J₂_shift HL φ χ (fin _ _ _ _) g g' (η := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (le_of_tendsto' t1 fun n => (cmp' _ (by positivity)).1) (ge_of_tendsto' t2 fun n => (cmp' _ (by positivity)).2)
  refine ⟨M₂, K, HL, F.full₂, Kf, fun h0 => J₂_pos HL ?_, fun φ χ h1 g g' => ⟨eq φ χ h1 g g', fin _ _ _ _⟩⟩
  rw [eq hatW hatW (fun x => ⟨hatW_le x, hatW_le x⟩), h0, zero_mul]

end CriticalFK.P290
