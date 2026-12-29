import CriticalFK.P2119Mass

/-! P2119: from the exact masses of the cells and the surgery to the exchange of one filling inside of an event of key and header. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 P564
open P1302 (callers CallerCode)

theorem typical_ae (c : FiniteChartCode) {P : ℝ} (hP : 0 < P) : ∀ᵐ x ∂pairLaw P, Typical c x := by
  have h : ∀ᵐ x ∂pairLaw P, 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x) := by
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
    exact Filter.Eventually.of_forall fun x hx => (P659.weight_support hx).2
  filter_upwards [h, P1920.good_ae c hP] with x h1 h2 using ⟨h2.1, h2.2.1, h2.2.2, h1.1, h1.2⟩

/-- Realized charts with the key k, the cut header in B and the fillings v at the entries I. -/
def event (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (k : RawChartKey c) (B : Set Header) (I : Finset ℕ) (v : I → S08.Filling) :
    Set PalmSample :=
  {x | (c.Realized x P m ∧ rawChartKey c x P m = k) ∧ cutHeader N (header c P m x) ∈ B ∧ ∀ i : I, fill c P m x i = v i}

theorem codes_length (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x : PalmSample) :
    (full c P m N x).1.1.2.length = (callers c).length := by simp [full, P1302.chartCode]

theorem fill_size {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {i n : ℕ} (h : (header c P m x).2 i = some n) :
    (fill c P m x i).1 = n := by
  obtain ⟨d, h1, h2⟩ := Option.map_eq_some_iff.1 h
  simp [fill, h1, h2]

theorem swap_le (h1 : CellLaw) (h2 : ReadSame) (h3 : Surgery) {c : FiniteChartCode} (hc : c.Separable) (hs : Shut c) {P : ℝ} (hP : 1 < P)
    (m : MosaicMarks) (N : ℕ) (k : RawChartKey c) (B : Set Header) (I : Finset ℕ) (v : I → S08.Filling) (i : I) (n : ℕ)
    (hB : ∀ h ∈ B, h.2 i = some n) (G : S08.Filling) (hG : G.1 = n) :
    pairLaw P (event c P m N k B I v) * atom G ≤ pairLaw P (event c P m N k B I (Function.update v i G)) * atom (v i) := by
  set μ := pairLaw P
  have hty : ∀ᵐ x ∂μ, Typical c x := typical_ae c (by linarith)
  let C : Data → Set PalmSample := fun D => {y | c.Realized y P m ∧ full c P m N y = D}
  let T : Set Data := {D | ∃ x ∈ event c P m N k B I v, Typical c x ∧ full c P m N x = D}
  have hx : ∀ D : T, ∃ x ∈ event c P m N k B I v, Typical c x ∧ full c P m N x = D.1 := fun D => D.2
  choose x xE xT xD using hx
  have hn : ∀ D : T, (header c P m (x D)).2 i = some n := fun D => hB (cutHeader N (header c P m (x D))) (xE D).2.1
  have hsur := fun D : T => h3 c hc hs P hP m N (x D) (xE D).1.1 (xT D) i n (hn D)
  choose s sx sg sy using hsur
  have hsy := fun D : T => sy D G hG
  choose y yR yT yD yK yH yS yF using hsy
  have hF : ∀ D, fill c P m (x D) i = v i := fun D => (xE D).2.2 i
  -- the exchange is injective
  have hinj : Function.Injective fun D : T => put c (s D) G (full c P m N (x D)) := by
    intro D D' h
    have h : put c (s D) G (full c P m N (x D)) = put c (s D') G (full c P m N (x D')) := h
    obtain ⟨-, -, e, -⟩ := h2 c hc hs P hP m N (y D) (y D') (yR D) (yT D) (yR D') (yT D') (by rw [yD, yD, h])
    have e1 : s D' = s D := by
      have := congrFun e i
      rw [yS, yS] at this
      exact Option.some.inj this
    have g1 := put_back (G := G) (sg D)
    have g2 := put_back (G := G) (sg D')
    rw [hF] at g1 g2
    rw [e1] at g2 h
    refine Subtype.ext ?_
    rw [← xD, ← xD, ← g1, ← g2, h]
  have hC : ∀ x, c.Realized x P m → Typical c x → NullMeasurableSet (C (full c P m N x)) μ ∧
      μ (C (full c P m N x)) = ENNReal.ofReal (P1920.zed P) * massD c P (full c P m N x) := fun x a b => h1 c hc hs P hP m N x a b
  have hratio : ∀ D : T, μ (C D.1) * atom G = μ (C (put c (s D) G (full c P m N (x D)))) * atom (v i) := by
    intro D
    have a1 := (hC _ (xE D).1.1 (xT D)).2
    have a2 := (hC _ (yR D) (yT D)).2
    rw [xD] at a1
    rw [yD] at a2
    have a3 := mass_ratio (P := P) (G := G) (sg D) (codes_length ..) (by rw [hG, fill_size (hn D)])
    rw [hF] at a3
    rw [a1, a2, mul_assoc, mul_assoc, a3, xD]
  have hdis : Pairwise (Function.onFun (AEDisjoint μ) fun D : T => C (put c (s D) G (full c P m N (x D)))) := by
    intro D D' hne
    refine Disjoint.aedisjoint (disjoint_left.2 fun z z1 z2 => hne (hinj (?_)))
    exact z1.2.symm.trans z2.2
  have hnull : ∀ D : T, NullMeasurableSet (C (put c (s D) G (full c P m N (x D)))) μ := fun D => by
    rw [← yD]; exact (hC _ (yR D) (yT D)).1
  calc μ (event c P m N k B I v) * atom G ≤ (∑' D : T, μ (C D.1)) * atom G := by
        gcongr
        refine (measure_mono_ae ?_).trans (measure_iUnion_le fun D : T => C D.1)
        filter_upwards [hty] with z hz hz'
        exact mem_iUnion.2 ⟨⟨_, z, hz', hz, rfl⟩, hz'.1.1, rfl⟩
    _ = (∑' D : T, μ (C (put c (s D) G (full c P m N (x D))))) * atom (v i) := by
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
        exact tsum_congr hratio
    _ = μ (⋃ D : T, C (put c (s D) G (full c P m N (x D)))) * atom (v i) := by rw [measure_iUnion₀ hdis hnull]
    _ ≤ _ := by
        refine mul_le_mul' (measure_mono_ae ?_) le_rfl
        filter_upwards [hty] with z hz hz'
        obtain ⟨D, z1, z2⟩ := mem_iUnion.1 hz'
        obtain ⟨e1, e2, -, e4⟩ := h2 c hc hs P hP m N (y D) z (yR D) (yT D) z1 hz (z2.trans (yD D).symm)
        refine ⟨⟨z1, e1.trans ((yK D).trans (xE D).1.2)⟩, ?_, fun i' => ?_⟩
        · rw [e2, yH]; exact (xE D).2.1
        · rw [e4, yF]
          by_cases hi : i' = i
          · subst hi; simp
          · have hi' : (i' : ℕ) ≠ i := fun h => hi (Subtype.ext h)
            rw [ite_eq_right hi', Function.update_of_ne hi]
            exact (xE D).2.2 i'

end CriticalFK.P2119
