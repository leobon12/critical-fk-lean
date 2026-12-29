import CriticalFK.P1257Levels
import CriticalFK.I01StatementsMetric
import CriticalFK.I01DefsCriticalExponent
import CriticalFK.S02ExistingProofs
import CriticalFK.P386Median
import CriticalFK.P383Coldboxes

/-! P1257: decay of all trunks of one critical disk (p. 178), for an arbitrary drawing, with
constants uniform in the window of the initial perimeter. The geometry is the one of the joined
spheres; its comparison with the original sphere is not made here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace CriticalFK.P1257
open I01 F14 S19

theorem scale_pos (P : ℝ) : 0 < S18.scale A P := S18.A_pos ..

/-- The power growth of (9.13) in the form which `U10_10_terminal` needs. -/
theorem scale_growth (h : I01.E9_13_actual) {ξ σ : ℝ} (hξ : CriticalExponent ξ) (h0 : 0 < σ)
    (h1 : σ < ξ) : ∃ c₀ > 0, ∀ P : ℝ, 1 ≤ P → c₀ * P ^ σ ≤ S18.scale A P := by
  obtain ⟨hpos, D, hD⟩ := hξ
  obtain ⟨K, hK, hg⟩ := (h ⟨ξ, hpos⟩ D hD).1 σ h0 h1
  refine ⟨S18.scale A 1 / K, div_pos (scale_pos 1) hK, fun P hP => ?_⟩
  have hP0 : 0 < P := by linarith
  have hp := Real.rpow_pos_of_pos hP0 σ
  have h2 := hg 1 P le_rfl hP
  rw [Real.div_rpow zero_le_one hP0.le, Real.one_rpow, div_le_iff₀ (scale_pos P)] at h2
  calc S18.scale A 1 / K * P ^ σ ≤ (K * (1 / P ^ σ) * S18.scale A P) / K * P ^ σ := by gcongr
    _ = S18.scale A P := by field_simp

theorem word_le_budget {q : ℕ} (y : S03.Disk q × (ℕ → Bool)) :
    ((balancedSegment (diskCode y.1 y.2)).word.length : ℝ) ≤ segmentBudget q := by
  have key : ∀ (p t : ℕ) (d : DiskCode), (runSegment p t d).word.length ≤ t := by
    intro p t
    induction t with
    | zero => intro d; simp [runSegment]
    | succ t ih =>
      intro d
      rw [runSegment]
      split_ifs
      · simpa [SegmentOutput.prepend] using ih d.retained
      · simp
  have h := key (diskCode y.1 y.2).perimeter (segmentBudget (diskCode y.1 y.2).perimeter)
    (diskCode y.1 y.2)
  rw [code_perimeter] at h
  unfold balancedSegment
  rw [code_perimeter]
  exact_mod_cast h

theorem lifetime_bounds {G : Geometry} (hG : Drawing G) {q : ℕ} (y : S03.Disk q × (ℕ → Bool)) :
    0 ≤ (G q y).lifetime ∧ (G q y).lifetime ≤ segmentBudget q := by
  rcases hG.life q y with h | h <;> rw [h]
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · exact ⟨Nat.cast_nonneg _, word_le_budget y⟩

/-- `I01.BadTimeBound_close` for one drawing (the colour in `c` is not read by `BadTimeBound`). -/
def BadTimeFor (G : Geometry) : Prop := ∀ (ξ : ℝ) (e : Exponents) (c : Buffers) (B C : ℝ),
  e.Admissible ξ → CriticalExponent ξ → StartClose e → c.Admissible → 0 < B → 0 < C →
  S19.BadTimeBound (experiment G ξ) e c B C

theorem badTimeFor_drawing (h : I01.BadTimeBound_close) (red : Bool) :
    BadTimeFor (I01.Coloured.drawing red 1) := fun ξ e c B C h1 h2 h3 h4 h5 h6 =>
  h ξ e ⟨c.cost, c.time, c.strip, red⟩ B C h1 h2 h3 h4 h5 h6

theorem SameBad.success {G : ℝ → Geometry} (h : SameBad G) (ell : ℝ) {q : ℕ}
    (x : S03.Disk q × (ℕ → Bool)) (e : Exponents) (c : Buffers) (scale T : ℝ) (k N : ℕ) :
    BadTimeSuccess (G ell q x) e c scale T k N ↔ BadTimeSuccess (G 1 q x) e c scale T k N := by
  unfold BadTimeSuccess badCount; rw [h]

/-- Some trunk of band `k`, reached before a crossing of `P`, with incidence costs at most `L`, has
two points at a distance larger than `K scale(P) exp(-k/16)`. -/
def LongTrunk (G : Geometry) (K L P : ℝ) (p : ℕ) : Set (S03.Disk p × (ℕ → Bool)) :=
  {x | ∃ (k : ℕ) (a : List ℕ) (q : ℕ) (y : S03.Disk q × (ℕ → Bool)),
    codeAt a (diskCode x.1 x.2) = some (diskCode y.1 y.2) ∧
    Reached P k (codeLine (diskCode x.1 x.2) a) ∧ Joins (G q y) L ∧
    ∃ u ∈ Icc 0 (G q y).lifetime, ∃ v ∈ Icc 0 (G q y).lifetime,
      K * S18.scale A P * Real.exp (-(k:ℝ)/16) <
        (G q y).distance ((G q y).blue u)
          ((G q y).blue v)}

/-- **All trunks of one critical disk**, uniformly in `ell`: `K` and the threshold for `n` come first.
The bad-time bound is used at `ell = 1` and carried over by the equality of the sets. -/
theorem disk_trunks (hE : I01.E9_13_actual) (hP : S19.ExpectedBandCounts) {G : ℝ → Geometry}
    (hG : ∀ ell, Drawing (G ell)) (hR : RecurrenceFor G) (hS : SameBad G) (hB : BadTimeFor (G 1))
    {a b C D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbC : b < C) (hD : 0 < D)
    {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ ell p, PerimeterWindow a b n p →
      diskLaw p (LongTrunk (G ell) K (D * Real.log (C * S03.B n)) (C * S03.B n) p) ≤
        ENNReal.ofReal η := by
  obtain ⟨ξ, hξ, hξ4⟩ := exists_criticalExponent S02.criticalMetricExists_proved
    (S19.L10_1_of (P386.MedianExponentBound_of P383.U10_1_coldboxes_of))
  obtain ⟨e, he, hclose, -⟩ := exists_closeExponents ξ hξ4
  let c : Buffers := ⟨1, 1, 1, false⟩
  have hc : c.Admissible := ⟨le_rfl, le_rfl, le_rfl⟩
  obtain ⟨ht, htr, hrs, hss, hσ, -⟩ := id he
  obtain ⟨c₀, hc₀, hgrow⟩ := scale_growth hE hξ (by linarith : 0 < e.sigma)
    (hσ.trans_le (min_le_left _ _))
  obtain ⟨Cr, hCr, J, N₀, hrec⟩ := hR ξ e c he hc
  obtain ⟨M₀, P₀, hP₀, hdecay⟩ := trunk_decay e ξ he Cr hCr J c₀ D hc₀ hD
  obtain ⟨M₁, hlev⟩ := levels_bound hP (hG 1) ξ e c
    (hB ξ e c 512 64 he hξ hclose hc (by norm_num) (by norm_num)) ha hab hbC hη
  let M := max M₀ (max M₁ N₀)
  obtain ⟨K, hK, hdecay⟩ := hdecay M (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  have hC : 0 < C := by linarith
  have hBt : Tendsto (fun n => C * S03.B n) atTop atTop := P70.B_tendsto.const_mul_atTop hC
  filter_upwards [hlev M ((le_max_left _ _).trans (le_max_right _ _)),
    hBt.eventually_ge_atTop P₀,
    ((Real.tendsto_log_atTop.comp hBt).const_mul_atTop hD).eventually_ge_atTop 1]
    with n hn hPn hLn ell p hp
  refine (measure_mono ?_).trans (hn p hp)
  rintro x ⟨k, addr, q, y, haddr, hreach, hjoin, u, hu, v, hv, hlong⟩
  by_contra hgood
  have hP1 : 1 < C * S03.B n := hP₀.trans_le hPn
  have hband : InPerimeterBand (C * S03.B n) k q := by
    have h := hreach.2
    rwa [codeLine_last, haddr, Option.map_some, Option.getD_some, code_perimeter] at h
  obtain ⟨hl0, hl⟩ := lifetime_bounds (hG ell) y
  refine absurd (hdecay _ hPn (S18.scale A (C * S03.B n)) _ (hgrow _ hP1.le) (zero_le_one.trans hLn)
    le_rfl q k hband (G ell q y) hjoin hl0 hl ?_ u hu v hv) (not_le.mpr hlong)
  intro N hN hkN
  refine hrec ell q y _ _ k N (scale_pos _) hLn ?_ hjoin ?_
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN)
  · by_contra hbad
    exact hgood ⟨k, N, hN, hkN, addr, _, haddr, hreach, q, y, rfl,
      fun h => hbad ((hS.success ell y e c _ _ k N).2 h)⟩

#print axioms disk_trunks
end CriticalFK.P1257
