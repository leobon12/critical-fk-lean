import CriticalFK.P1875Defs
import CriticalFK.P1875Metric
import CriticalFK.P1465Certificate

/-! P1875: the success relation of a shortcut in coordinates of its cell: a metric part, read through distance functions, and
the certificate, read from the upper profiles. The certificate goes over to a moved place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465

/-- The sets in which distances are measured: the band, the corridors, the outer balls. -/
abbrev Piece (n : ℕ) := Unit ⊕ Fin n ⊕ (Fin n × Fin 2)

def cell (r : CapShape) : Piece r.bins → Set ℂ
  | .inl _ => H20.band 1
  | .inr (.inl k) => r.V k
  | .inr (.inr (k, j)) => Metric.ball (r.tip k j) r.wide

theorem band_open (t : ℝ) : IsOpen (H20.band t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem cell_open {r : CapShape} (h : r.Geometry) (i : Piece r.bins) : IsOpen (cell r i) := by
  rcases i with _ | k | ⟨k, j⟩
  · exact band_open 1
  · exact (h.2.2.2 k).1
  · exact Metric.isOpen_ball

theorem cell_band {r : CapShape} (h : r.Geometry) (h1 : r.scale = 1) (i : Piece r.bins) : cell r i ⊆ H20.band 1 := by
  rcases i with _ | k | ⟨k, j⟩
  · exact subset_rfl
  · have := (h.2.2.2 k).2.2.2.1; rw [h1] at this; exact subset_closure.trans this
  · have := ((h.2.2.2 k).2.2.2.2.1 j).1; rw [h1] at this; exact Metric.ball_subset_closedBall.trans this

def cellWin (r : CapShape) (i : Piece r.bins) : Window := ⟨interior (cell r i), isOpen_interior⟩

theorem cellWin_eq {r : CapShape} (h : r.Geometry) (i : Piece r.bins) : (cellWin r i : Set ℂ) = cell r i :=
  (cell_open h i).interior_eq

/-- The metric part of a shortcut from P to Q with budget T, for distance functions δ; the outer balls are tested on the sets S. -/
def Fits (r : CapShape) (C : Fin r.bins → Set ℂ) (S : Fin r.bins → Fin 2 → Set ℂ) (c₁ : ℝ≥0) (a A e : ℝ)
    (δ : Piece r.bins → ℂ → ℂ → ℝ≥0∞) (k : Fin r.bins) (P Q : ℂ) (T : ℝ≥0) : Prop :=
  (P ∈ Metric.ball (r.tip k 0) r.rad ∧ Q ∈ Metric.ball (r.tip k 1) r.rad) ∧ (P ∈ C k ∧ Q ∈ C k) ∧
  ENNReal.ofReal a ≤ δ (.inl ()) P Q ∧ δ (.inl ()) P Q ≤ ENNReal.ofReal A ∧
  δ (.inr (.inl k)) P Q ≤ ENNReal.ofReal r.corridor ∧
  (∀ j, ∀ w ∈ S k j, δ (.inr (.inr (k, j))) w (![P, Q] j) ≤ ENNReal.ofReal e) ∧
  (T : ℝ≥0∞) ≤ c₁ * δ (.inl ()) P Q

/-- The certificate, read from the upper profiles y of the tests with support in the band at the place (z,r). -/
def Cert (z : ℂ) (r : ℝ) (y : ℕ → ℝ≥0∞) (C : Set ℂ) (P Q : ℂ) (T : ℝ≥0) : Prop :=
  ∀ c, testSupport (endTest c) ⊆ mv z r '' H20.band 1 → pt (mv z r P) ∈ region c.1 0 → pt (mv z r Q) ∈ region c.2.1 0 →
    (∀ w ∈ C, pt (mv z r w) ∈ region c.2.2 0) → y (endTest c) ≤ T

theorem Cert.congr {z : ℂ} {r : ℝ} {y y' : ℕ → ℝ≥0∞} {C : Set ℂ} {P Q : ℂ} {T : ℝ≥0} (h : Cert z r y C P Q T)
    (hy : ∀ q, testSupport q ⊆ mv z r '' H20.band 1 → y' q = y q) : Cert z r y' C P Q T :=
  fun c hc h1 h2 h3 => (hy _ hc).trans_le (h c hc h1 h2 h3)

theorem mv_continuous (z : ℂ) (r : ℝ) : Continuous (mv z r) := by unfold mv; fun_prop

theorem testCode_end (c : RegionCode × RegionCode × RegionCode) :
    testCode (endTest c) = P570.visitCode 1 (fun i => if i = 0 then c.1 else c.2.1) (fun _ => c.2.2) c.2.2 := by
  simp [testCode, endTest, P570.visitTest]

/-- Three regions into three regions: the tests go over. -/
theorem testInto_end {z a : ℂ} {c c' : RegionCode × RegionCode × RegionCode} (h0 : RegionInto z a c.1 c'.1)
    (h1 : RegionInto z a c.2.1 c'.2.1) (h2 : RegionInto z a c.2.2 c'.2.2) :
    TestInto z a (testCode (endTest c)) (testCode (endTest c')) := by
  rw [testCode_end, testCode_end]
  refine ⟨?_, h2, ?_⟩
  · simp [P570.visitCode, List.range_succ, h0, h1]
  · simp [P570.visitCode, List.range_succ, h2]

/-- A small code around a compact set whose image lies in the region c'. -/
theorem exists_into {z : ℂ} {r : ℝ} {K : Set ℂ} (hK : IsCompact K) {c' : RegionCode} {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O)
    (h : ∀ w ∈ K, pt (mv z r w) ∈ region c' 0) :
    ∃ c : RegionCode, (∀ w ∈ K, pt w ∈ region c 0) ∧ RegionInto z r c c' ∧
      ∃ k, ∀ u ∈ region c (P570.slack k), ∀ y, dist y u < P570.slack k → y ∈ pt '' O := by
  have hopen : IsOpen (O ∩ {w | pt (mv z r w) ∈ region c' 0}) :=
    hO.inter ((P571.region_open c' 0).preimage (OnePoint.continuous_coe.comp (mv_continuous z r)))
  obtain ⟨c, hc, hc'⟩ := P570.code_margin (hK.image OnePoint.continuous_coe) (OnePoint.isOpenMap_coe _ hopen)
    (image_mono fun w hw => ⟨hKO hw, h w hw⟩)
  obtain ⟨k, hk⟩ := hc'.exists
  refine ⟨c, fun w hw => hc ⟨w, hw, rfl⟩, ⟨k, fun w hw => ?_⟩, k, fun u hu y hy => ?_⟩
  · obtain ⟨v, hv, he⟩ := hk _ hw _ (by rw [dist_self]; exact P570.slack_pos k)
    rw [← OnePoint.coe_injective he]; exact hv.2
  · exact image_mono inter_subset_left (hk u hu y hy)

/-- **The certificate of the moved profiles is the certificate in the moved place.** -/
theorem Cert.move {z z' : ℂ} {r r' : ℝ} {y : ℕ → ℝ≥0∞} {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ H20.band 1) {P Q : ℂ} (hP : P ∈ C) (hQ : Q ∈ C) {T : ℝ≥0} (hr : 0 < r)
    (h : Cert z r (movedTest z' r' y) C P Q T) : Cert (mv z' r' z) (r' * r) y C P Q T := by
  intro c' _ h0 h1 h2
  have hO : IsOpen (mv z r '' H20.band 1) := by
    have e : mv z r '' H20.band 1 = (plc z r ⟨H20.band 1, band_open 1⟩ : Set ℂ) := by
      ext p; exact ⟨fun ⟨w, hw, h⟩ => (mem_plc_iff hr).2 ⟨w, hw, h⟩, fun h => (mem_plc_iff hr).1 h⟩
    rw [e]; exact (plc _ _ _).isOpen
  have sub {X : Set ℂ} (hX : X ⊆ C) : mv z r '' X ⊆ mv z r '' H20.band 1 := image_mono (hX.trans hCb)
  obtain ⟨A0, a1, a2, -⟩ := exists_into (z := z') (r := r') (c' := c'.1)
    ((isCompact_singleton (x := P)).image (mv_continuous z r)) hO (sub (singleton_subset_iff.2 hP)) (by simpa [mv_mv] using h0)
  obtain ⟨A1, b1, b2, -⟩ := exists_into (z := z') (r := r') (c' := c'.2.1)
    ((isCompact_singleton (x := Q)).image (mv_continuous z r)) hO (sub (singleton_subset_iff.2 hQ)) (by simpa [mv_mv] using h1)
  obtain ⟨A2, d1, d2, k, d3⟩ := exists_into (z := z') (r := r') (c' := c'.2.2) (hC.image (mv_continuous z r)) hO (sub subset_rfl)
    (by simpa [mv_mv] using h2)
  have hs := h (A0, A1, A2) (endTest_support d3) (a1 _ ⟨P, rfl, rfl⟩) (b1 _ ⟨Q, rfl, rfl⟩) fun w hw => d1 _ ⟨w, hw, rfl⟩
  exact (le_iSup₂ (f := fun q' (_ : TestInto z' r' (testCode (endTest (A0, A1, A2))) (testCode q')) => y q')
    (endTest c') (testInto_end a2 b2 d2)).trans hs

/-- Other units. -/
theorem Cert.unit {z : ℂ} {r : ℝ} {y : ℕ → ℝ≥0∞} {C : Set ℂ} {P Q : ℂ} {T u : ℝ≥0} (hu : u ≠ 0)
    (h : Cert z r (fun q => y q / u) C P Q T) : Cert z r y C P Q (T * u) := fun c h0 h1 h2 h3 => by
  have := h c h0 h1 h2 h3
  rwa [ENNReal.div_le_iff (ENNReal.coe_ne_zero.2 hu) ENNReal.coe_ne_top, ← ENNReal.coe_mul] at this

/-! ### The relation and its measurability -/

/-- Choices of a shortcut: bin, ends, budget. -/
abbrev Datum (n : ℕ) := Fin n × ℂ × ℂ × ℝ≥0

/-- Success of the datum v for the local field f and the upper profiles y, at the place (10,t). -/
def Good (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (r : CapShape) (C : Fin r.bins → Set ℂ) (S : Fin r.bins → Fin 2 → Set ℂ)
    (c₁ : ℝ≥0) (a A e t : ℝ) {W : Window} (f : Fld W) (y : ℕ → ℝ≥0∞) (v : Datum r.bins) : Prop :=
  Fits r C S c₁ a A e (fun i u w => ld ξ D (plc 10 t (cellWin r i)) f (mv 10 t u) (mv 10 t w)) v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
    Cert 10 t y (C v.1) v.2.1 v.2.2.1 v.2.2.2

end CriticalFK.P1875
