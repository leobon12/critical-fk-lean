import CriticalFK.P909Contracts
import CriticalFK.P909Root
import CriticalFK.P910Consistent
import CriticalFK.P482Main

/-! P909: along one subsequence there are finally no macroscopic unbalanced rings above the leaves and no macroscopic pinches at all;
hence the leaves have frames with the right boundary labels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P909
open S48 P658 P910

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Finally no pinch of relative size `η` at the caller at `a`. -/
def Unpinched (X : ℕ → FanInput) (w : ℕ → Window) (a : List ℕ) : Prop :=
  ∀ η > 0, ∀ᶠ n in atTop, ∀ J, I01.joinedDisk (X n).1.2 = some J → ∀ c, fanFrom J (X n).2 (w n) a = some c →
    c.disk.filling ∉ P487.pinched η

def badLook' (K : ℕ) (κ : Bool × ℕ) : Set Look :=
  if κ.1 then oddLook K (1 / ((κ.2 : ℝ) + 1)) (1 / ((κ.2 : ℝ) + 1)) else pinchLook K (1 / ((κ.2 : ℝ) + 1))

theorem badLook_anti {K K' : ℕ} (h : K ≤ K') (κ : Bool × ℕ) : badLook' K' κ ⊆ badLook' K κ := by
  unfold badLook'
  split_ifs
  · exact fun l hl => ⟨h.trans hl.1, hl.2⟩
  · exact fun l hl => ⟨h.trans hl.1, hl.2⟩

theorem badLook_root (hB : FanBranch) (κ : Bool × ℕ) {η : ℝ≥0∞} (hη : 0 < η) : ∃ K, ∀ k w, fanLaw k (hit w [] 0 (badLook' K κ)) ≤ η := by
  unfold badLook'
  split_ifs
  · exact root_odd hB (by positivity) (by positivity) hη
  · exact root_pinch (by positivity) hη

theorem discrepancy_mono {r : List ℕ} {ε ε' : ℝ} (h : ε' ≤ ε) (hr : S08.RingDiscrepancy r ε) : S08.RingDiscrepancy r ε' :=
  hr.imp fun _ hi => ⟨hi.1, h.trans_lt hi.2⟩

theorem pinched_anti {ε ε' : ℝ} (h : ε' ≤ ε) : P487.pinched ε ⊆ P487.pinched ε' := fun F hF =>
  show ε' * F.1 ≤ _ from (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hF

/-- The number of steps is below the square of the perimeter. -/
theorem short_word (V : ℝ) (hV : 0 ≤ V) : ∃ P : ℕ, ∀ p ≥ P, ∀ l : ℕ, |(l : ℝ) / F05.peelingTime p - V| < 1 → l ≤ p ^ 2 := by
  refine ⟨max 3 ⌈(V + 1) * (Real.pi ^ 2 / 2)⌉₊, fun p hp l hl => ?_⟩
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (le_max_left _ _).trans hp
  have h4 : (V + 1) * (Real.pi ^ 2 / 2) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)
  have h5 : 1 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
  have hT : F05.peelingTime p ≤ Real.pi ^ 2 / 2 * p := div_le_self (by positivity) h5
  have hT0 : 0 < F05.peelingTime p := by unfold F05.peelingTime; positivity
  have h6 : (l : ℝ) < (V + 1) * F05.peelingTime p := by
    rw [← div_lt_iff₀ hT0]; linarith [(abs_lt.1 hl).2]
  have h7 : (l : ℝ) ≤ (p : ℝ) ^ 2 := by
    calc (l : ℝ) ≤ (V + 1) * (Real.pi ^ 2 / 2 * p) := h6.le.trans (by gcongr)
      _ = (V + 1) * (Real.pi ^ 2 / 2) * p := by ring
      _ ≤ p * p := by gcongr
      _ = _ := by ring
  exact_mod_cast h7

theorem calm_sub [StandardBorelSpace Ω] [StandardBorelSpace Z] (hB : FanBranch) {Φ : FanSpace T Z} (hΦ : IsFan Φ) {W : Type} [MeasurableSpace W]
    (d : ℕ) {k : ℕ → ℕ} {w : ℕ → Window} {Q : Measure W} {X : ℕ → W → FanInput} {g : W → Z} (hw : Approaches Φ k w) (hQ : Joint Φ k Q X g)
    (hN : ∀ᵐ v ∂Q, NumberConvergence Φ (fun n => X n v) w (g v) d) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ v ∂Q, (∀ a : List ℕ, a.length < d → Calm (fun n => X (s n) v) (w ∘ s) a) ∧
      ∀ a : List ℕ, a.length ≤ d → Unpinched (fun n => X (s n) v) (w ∘ s) a := by
  have := hQ.1
  obtain ⟨s, hs, hbad⟩ := P187.borel_cantelli (Q := Q) (ι := (Bool × ℕ) × List ℕ)
    (B := fun κ n => X n ⁻¹' hit (w n) κ.2 κ.2.length (badLook' (Nat.sqrt (k n)) κ.1)) (by
      rintro ⟨κ, a⟩
      refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
      obtain ⟨K, hK⟩ := badLook_root hB κ hη
      filter_upwards [(sqrt_tendsto.comp hw.1).eventually_ge_atTop K] with n hn
      refine (Measure.le_map_apply (hQ.2.1 n).aemeasurable _).trans ?_
      rw [hQ.2.2.1 n]
      exact (measure_mono (hit_mono _ _ _ (badLook_anti hn κ))).trans (Branching_of hB _ η hK (k n) (w n) a))
  refine ⟨s, hs, ?_⟩
  have hper : ∀ᵐ v ∂Q, ∀ n, (X n v).1.1 = k n := ae_all_iff.2 fun n => by
    have h1 := fanLaw_perimeter (k n)
    rw [← hQ.2.2.1 n] at h1
    exact ae_of_ae_map (hQ.2.1 n).aemeasurable h1
  have hfan : ∀ᵐ v ∂Q, Regular Φ (g v) := by
    have h1 := FanRegular_of Ω Z T Φ hΦ
    rw [← hQ.2.2.2.2] at h1
    exact ae_of_ae_map hQ.2.2.2.1.aemeasurable h1
  filter_upwards [hbad, hN, hper, hfan] with v v1 v2 v3 v4
  have hsz := v4.2.2.2.1
  have h0 : Tendsto (fun n => (X n v).1.1) atTop atTop := by simp only [v3]; exact hw.1
  -- robust callers with a large perimeter
  have key (a : List ℕ) (ha : a.length ≤ d) : ∀ᶠ N in atTop, ∀ J c, I01.joinedDisk (X N v).1.2 = some J → fanFrom J (X N v).2 (w N) a = some c →
      Robust J (X N v).2 (w N) a a.length ∧ Nat.sqrt (k N) ≤ c.disk.filling.1 ∧ (a.length < d →
        PathNearLate 1 c.disk.filling.1 (callerSplit (seeded J (X N v).2) c) (callerSteps (seeded J (X N v).2) c) (Φ.path (g v) a)) := by
    have hε : 0 < min (Φ.size (g v) a / 2) 1 := lt_min (half_pos (hsz a)) one_pos
    filter_upwards [robust_eventually h0 v2 hsz a ha a.length, size_near v2 ha hε, size_near v2 ha one_pos,
      hw.1.eventually (sqrt_small (half_pos (hsz a))), h0.eventually_gt_atTop 0] with N h1 h2 h2' h3 h4 J c hJ hc
    obtain ⟨J', hJ', c', hc', h5, -⟩ := h2
    obtain rfl := Option.some.inj (hJ.symm.trans hJ')
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨J', hJ', c', hc', -, h6⟩ := h2'
    obtain rfl := Option.some.inj (hJ.symm.trans hJ')
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    have h4' : (0 : ℝ) < k N := by rw [← v3 N]; exact_mod_cast h4
    replace h5 : |(c.disk.filling.1 : ℝ) / k N - Φ.size (g v) a| < min (Φ.size (g v) a / 2) 1 := by rw [← v3 N]; exact h5
    rw [abs_lt] at h5
    have h8 : Φ.size (g v) a / 2 * k N < c.disk.filling.1 := by
      rw [← lt_div_iff₀ h4']
      linarith [h5.1, min_le_left (Φ.size (g v) a / 2) 1]
    exact ⟨h1 J hJ, by exact_mod_cast h3.trans h8.le, h6⟩
  have away (a : List ℕ) (ha : a.length ≤ d) (κ : Bool × ℕ) : ∀ᶠ n in atTop, ∀ J c, I01.joinedDisk (X (s n) v).1.2 = some J →
      fanFrom J (X (s n) v).2 (w (s n)) a = some c → look (seeded J (X (s n) v).2) c ∉ badLook' (Nat.sqrt (k (s n))) κ := by
    filter_upwards [v1 (κ, a), hs.tendsto_atTop.eventually (key a ha)] with n n1 n2 J c hJ hc hbad
    exact n1 ⟨J, hJ, c, hc, (n2 J c hJ hc).1, hbad⟩
  constructor
  · intro a ha δ hδ ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hδ hε)
    obtain ⟨P, hP⟩ := short_word (Φ.path (g v) a).1.toReal ENNReal.toReal_nonneg
    filter_upwards [away a ha.le (true, j), hs.tendsto_atTop.eventually (key a ha.le),
      hs.tendsto_atTop.eventually ((sqrt_tendsto.comp hw.1).eventually_ge_atTop P)] with n n1 n2 n3 J hJ c hc side runs hmem hbig hdis
    obtain ⟨-, m2, m3⟩ := n2 J c hJ hc
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
    have hlen := hP c.disk.filling.1 (le_trans n3 m2) _ (m3 ha).2
    have hp : (0 : ℝ) ≤ c.disk.filling.1 := Nat.cast_nonneg _
    have hle : 1 / ((j : ℝ) + 1) * c.disk.filling.1 ≤ δ * c.disk.filling.1 :=
      mul_le_mul_of_nonneg_right (hj.le.trans (min_le_left _ _)) hp
    refine n1 J c hJ hc ?_
    rw [badLook', ite_eq_left rfl]
    refine ⟨m2, i, lt_of_lt_of_le hi hlen, .face side runs, by
      change (callerSteps (seeded J (X (s n) v).2) c)[i]? = _
      rw [List.getElem?_eq_getElem hi, he], ?_, discrepancy_mono (hj.le.trans (min_le_right _ _)) hdis⟩
    exact hbig.imp (fun h => Nat.ceil_le.2 (hle.trans h)) (fun h => Nat.ceil_le.2 (hle.trans h))
  · intro a ha η hη
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
    filter_upwards [away a ha (false, j), hs.tendsto_atTop.eventually (key a ha)] with n n1 n2 J hJ c hc hp
    refine n1 J c hJ hc ?_
    rw [badLook', ite_eq_right (by simp)]
    exact ⟨(n2 J c hJ hc).2.1, pinched_anti hj.le hp⟩

/-- Boundary frames at one address, from the absence of pinches. -/
theorem frames_of (hU : UnpinchedFrame) {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ}
    (h0 : Tendsto (fun n => (X n).1.1) atTop atTop) (hN : NumberConvergence Φ X w z d) (hR : Regular Φ z) {a : List ℕ} (ha : a.length ≤ d)
    (hP : Unpinched X w a) : ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, I01.joinedDisk (X n).1.2 = some J ∧ ∃ c, fanFrom J (X n).2 (w n) a = some c ∧
      ∃ F : Frame c.disk.filling, BoundaryNear ε F (Φ.rooted z a) := by
  intro ε hε
  obtain ⟨η, hη, K, hK⟩ := hU _ (hR.2.2.1 a) ε hε
  have hs := hR.2.2.2.1 a
  filter_upwards [hP η hη, size_near hN ha (half_pos hs), h0.eventually_ge_atTop ⌈(K + 1 : ℝ) / (Φ.size z a / 2)⌉₊, h0.eventually_gt_atTop 0]
    with n n1 ⟨J, hJ, c, hc, n2, _⟩ n3 n4
  have hP' : (0 : ℝ) < (X n).1.1 := by exact_mod_cast n4
  have h1 : Φ.size z a / 2 * (X n).1.1 < c.disk.filling.1 := by
    rw [← lt_div_iff₀ hP']; linarith [(abs_lt.1 n2).1]
  have h2 : (K : ℝ) + 1 ≤ Φ.size z a / 2 * (X n).1.1 := by
    have := (Nat.le_ceil _).trans (show ((⌈(K + 1 : ℝ) / (Φ.size z a / 2)⌉₊ : ℕ) : ℝ) ≤ (X n).1.1 by exact_mod_cast n3)
    rw [div_le_iff₀ (half_pos hs)] at this; linarith
  have h3 : K + 1 ≤ c.disk.filling.1 := by exact_mod_cast h2.trans h1.le
  obtain ⟨I, hI⟩ := (P481.CapSphere_of c.disk.filling (by omega)).1
  obtain ⟨F, -, hF⟩ := hK c.disk.filling (by omega) (n1 J hJ c hc) I hI
  exact ⟨J, hJ, c, hc, F, hF⟩

end CriticalFK.P909
#print axioms CriticalFK.P909.calm_sub
#print axioms CriticalFK.P909.frames_of
