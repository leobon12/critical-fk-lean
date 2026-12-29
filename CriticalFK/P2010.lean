import CriticalFK.P2010Fan
import CriticalFK.P2010Events
import CriticalFK.P1172Plan
import CriticalFK.P1419Final
import CriticalFK.P1420
import CriticalFK.P1491Plan

/-! P2010: the labels of the frontiers and the estimates of `P1172` in the frame of one disk (`P1491.GapLabels`). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2010
open S48 I01 S03 P660 P1172

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem pair_code {s : Z → List ℕ → ℕ → ℝ} : ByCode (Pair Φ s) := fun h H => ⟨fineAt_congr Φ h H.1, labelSeen_congr h H.2⟩

theorem clock_root (hΦ : IsFan Φ) : ∀ᵐ z ∂Φ.law, S07.IntrinsicClock (T.path (Φ.node z [])) :=
  ae_of_ae_map (hΦ.2.2.2.2.1 []).aemeasurable ((node_law hΦ []).ae_le (P1418.clock_tree hΦ.1))

theorem step_root (hΦ : IsFan Φ) : ∀ᵐ z ∂Φ.law, S48.StepGeometry (T.step (Φ.node z [])) := (fan_good hΦ).mono fun _ h => (h []).1

/-- From the countable form to all points of the cells, in a resolved frame. -/
theorem label_of {z : Z} (hg : S48.StepGeometry (T.step (Φ.node z []))) (hI : S07.IntrinsicClock (T.path (Φ.node z []))) {ε δ : ℝ} (hδ : 0 < δ)
    (hle : δ ≤ ε / 2 / 2) {x : FanInput} {F : Frame x.1} {d D : ℕ} (hF : FlagsNear (ε / 2) ∅ F) (H : LabelSeen Φ D δ x F z) :
    P1491.LabelFine Φ d ε x F z := by
  obtain ⟨c, hc, H⟩ := H
  refine ⟨c, hc, fun i st o hi hl ho => ?_⟩
  have hp : 0 ≤ F05.peelingTime (x.1.1 : ℝ) := by unfold F05.peelingTime; positivity
  obtain ⟨β, h1, n, h2⟩ := H i st o hi (hl.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (by linarith) _) hp)) ho
  obtain ⟨t, post, r, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h2.sound hg hI
  refine ⟨t, post, r, k1, k2, k3, k4, k5.trans_le (by linarith), k6.trans_lt (by linarith), k7.trans_le (by linarith), fun s hs p hp => ?_⟩
  obtain rfl := h1 s hs
  have hcell : ∀ p ∈ dartCell F.cap β, F.place p ∈ closedDisc := fun p hp =>
    P492.frame_dart_closed P481.CapSphere_of F β (mem_image_of_mem _ hp)
  have hp : p ∈ dartCell F.cap β := (Set.ext_iff.1 (sideCell_dart F.cap β) p).1 hp
  have hq := dot_mem F.cap β n
  have h3 : dist (F.place p) (F.place (dot F.cap β n)) < ε / 2 := by
    have g1 := hcell _ hp
    have g2 := hcell _ hq
    revert hp hq g1 g2
    generalize dot F.cap β n = q
    unfold dartCell
    cases F.cap.darts.symm (.inl (.inl β)) with
    | inl t =>
      rintro ⟨a, rfl⟩ ⟨b, rfl⟩ g1 g2
      rcases hF t with h | ⟨K, hK, -⟩
      · exact h a b g1 g2
      · exact hK.elim
    | inr v =>
      intro hp hq _ _
      obtain rfl : p = _ := hp
      obtain rfl : q = _ := hq
      rw [dist_self]; linarith
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le h3 k8).trans_le (by linarith))
end

section
variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- **Couplings near to one depth, with the estimates in the same frame.** -/
theorem near_coupled (hΦ : IsFan Φ) (h0 : Φ.start = none)
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, P191.CoupledUpTo ε (fanLaw k) Φ.law (NearWith Φ (Pair Φ (modulus Φ)) (d + 1) ε) := by
  by_contra hcon
  have hf : ∀ N, ∃ k ≥ N, ¬ P191.CoupledUpTo ε (fanLaw k) Φ.law (NearWith Φ (Pair Φ (modulus Φ)) (d + 1) ε) := by
    intro N
    by_contra! h
    exact hcon (eventually_atTop.2 ⟨N, h⟩)
  choose k hk hbad using hf
  have hkw : P658.Approaches Φ k (fun _ => none) := ⟨tendsto_atTop_mono hk tendsto_id, fun _ => h0⟩
  have hall : AllCoupled T d := fan_all P655.FanStart_of fanStep d
  obtain ⟨r, hr, Q₀, hQ₀, hR₀⟩ := rawCoupling Ω T d hall Z Φ hΦ k _ hkw
  obtain ⟨s, hs, hS⟩ := refineCoupling Ω Z T Φ hΦ d (k ∘ r) _ Q₀ (P658.approaches_subseq hkw hr) hQ₀ hR₀
  have hlaw := P658.sequenceLaw_sub hQ₀ s
  set Q := Q₀.map (P658.reindex s) with hQ
  have := hQ₀.1
  have := hlaw.1
  have hE (n : ℕ) : NullMeasurableSet {v : (ℕ → FanInput) × Z | NearWith Φ (Pair Φ (modulus Φ)) (d + 1) ε (v.1 n) v.2} Q :=
    events (f := fun v : (ℕ → FanInput) × Z => v.1 n) (g := Prod.snd) hΦ pair_code (fun d ε hε x => pair_null hΦ (P1418.Gap1_of Ω Z T Φ hΦ) d hε x) (by fun_prop) measurable_snd hlaw.2.2 (d + 1) hε
  have hgood : ∀ᵐ v ∂Q, ∀ᶠ n in atTop, NearWith Φ (Pair Φ (modulus Φ)) (d + 1) ε (v.1 n) v.2 := by
    apply P192.ae_map_push (P658.measurable_reindex s)
    have hcl : ∀ᵐ v ∂Q₀, S07.IntrinsicClock (T.path (Φ.node v.2 [])) :=
      ae_of_ae_map measurable_snd.aemeasurable (hQ₀.2.2.symm ▸ clock_root hΦ)
    filter_upwards [hS, hcl] with v hv hI
    exact near_seen P481.CapSphere_of P489.LevelMap_of P490.LevelLifts_of (P482.NearHomeomorphism_of P481.CapSphere_of)
      (P491.LevelNear_of P481.CapSphere_of) P1419.Gap2_of P1420.Gap3_of callerDarts (modGood hv.2.1.1) hI hv (Nat.succ_pos d) ε hε
  obtain ⟨n, hn⟩ := ((P492.measure_bad_tendsto hE hgood).eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  apply hbad (r (s n))
  have hm : Measurable (fun v : (ℕ → FanInput) × Z => (v.1 n, v.2)) := by fun_prop
  have hR1 : (Q.map fun v => (v.1 n, v.2)).map Prod.fst = fanLaw (k (r (s n))) := by
    rw [Measure.map_map measurable_fst hm]; exact hlaw.2.1 n
  have hR2 : (Q.map fun v => (v.1 n, v.2)).map Prod.snd = Φ.law := by
    rw [Measure.map_map measurable_snd hm]; exact hlaw.2.2
  refine ⟨Q.map fun v => (v.1 n, v.2), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, hR1, hR2, ?_⟩
  change (Q.map fun v => (v.1 n, v.2)) {v | NearWith Φ (Pair Φ (modulus Φ)) (d + 1) ε v.1 v.2}ᶜ ≤ _
  rw [Measure.map_apply₀ hm.aemeasurable (events (f := Prod.fst) (g := Prod.snd) hΦ pair_code (fun d ε hε x => pair_null hΦ (P1418.Gap1_of Ω Z T Φ hΦ) d hε x) measurable_fst measurable_snd hR2
    (d + 1) hε).compl]
  exact hn.le

/-- **One disk, with the estimates and the labels in the same frame.** -/
theorem both_coupled (hM : S48.FanMesh)
    (hΦ : IsFan Φ) (h0 : Φ.start = none) : DiskCoupled Φ (P1491.Both Φ) := by
  intro d ε hε
  obtain ⟨D, hD, δ, hδ, hδε, N, A, hA, hsmall, hres⟩ := uniform_frame hΦ
    (P913.resolution hM Ω Z T Φ hΦ h0 fun D => fan_all P655.FanStart_of fanStep D) (d + 1) (half_pos hε) (half_pos hε)
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  filter_upwards [near_coupled hΦ h0 D hδ, eventually_ge_atTop N, eventually_gt_atTop 0]
    with k ⟨Q, hprob, hfst, hsnd, hbad⟩ hk hk0
  have hper : ∀ᵐ v ∂Q, v.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ P658.fanLaw_perimeter k)
  refine ⟨Q, hprob, hfst, hsnd, ?_⟩
  have hsub : {v | ¬ FullWith Φ (P1491.Both Φ) d ε v.1 v.2} ≤ᵐ[Q]
      {v | ¬ NearWith Φ (Pair Φ (modulus Φ)) (D + 1) δ v.1 v.2} ∪ (Prod.snd ⁻¹' Aᶜ) := by
    have hreg : ∀ᵐ v ∂Q, S48.StepGeometry (T.step (Φ.node v.2 [])) ∧ S07.IntrinsicClock (T.path (Φ.node v.2 [])) :=
      ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ (step_root hΦ).and (clock_root hΦ))
    filter_upwards [hper, hreg] with v hv hr
    intro hfull
    by_cases hn : NearWith Φ (Pair Φ (modulus Φ)) (D + 1) δ v.1 v.2
    · refine .inr fun hz => hfull ?_
      obtain ⟨F, hF, g1, g2, g3⟩ := hn
      obtain ⟨g4, g5⟩ := hres v.2 hz v.1 (hv.symm ▸ hk) F hF g1 g2
      exact ⟨F, hF, P492.spatialNear_mono (half_le_self hε.le) g4, P914.areaNear_mono (half_le_self hε.le) g5,
        P658.callersNear_mono hδ (by linarith) (by omega) g2, fineAt_mono hδ (by linarith) (by omega) g3.1,
        label_of hr.1 hr.2 hδ hδε g4.2.1 g3.2⟩
    · exact .inl hn
  have hsecond : Q (Prod.snd ⁻¹' Aᶜ) = Φ.law Aᶜ := by rw [← hsnd, Measure.map_apply measurable_snd hA.compl]
  calc Q {v | ¬ FullWith Φ (P1491.Both Φ) d ε v.1 v.2}
      ≤ Q ({v | ¬ NearWith Φ (Pair Φ (modulus Φ)) (D + 1) δ v.1 v.2} ∪ (Prod.snd ⁻¹' Aᶜ)) := measure_mono_ae hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (ε / 2) := add_le_add hbad (hsecond ▸ hsmall)
    _ = ENNReal.ofReal (δ + ε / 2) := (ENNReal.ofReal_add hδ.le (half_pos hε).le).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
end

/-- **`P1491.GapLabels`.** -/
theorem GapLabels_of (hM : CriticalFK.S48.FanMesh) : CriticalFK.P1491.GapLabels :=
  fun _ _ _ _ _ _ _ _ hΦ h0 => both_coupled hM hΦ h0

end CriticalFK.P2010

#print axioms CriticalFK.P2010.GapLabels_of
