import CriticalFK.P2262Fall
import CriticalFK.P2219

/-! P2262, part 6: the same for every caller of almost every sample (`fall_all`), by `P1645.ChainLaw`: the path of a caller is free, given the paths above it. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open S08 S07 I01 P1645 P143 P1644
open P1153 (path tot)
open P2186 (Hit hit_null caller_miss)

/-- What is above a caller of depth n (`P1645.above`). -/
abbrev Above (n : ℕ) := (Fin n → S12.SidePath) × (Fin n → ℝ) × ℝ

/-- A property which holds for almost every path of the split, for almost all that is above it, holds for the callers. -/
theorem caller_ae (hC : ChainLaw) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law] (hp : P965.Extraction p) (hm : HasMosaicLimits p) (s : Bool) (a : List ℕ)
    {B : Set ((Above a.length × ℝ) × S12.SidePath)} (hB : ∀ (ν : Measure ((Above a.length × ℝ) × S12.SidePath)) [SFinite ν], NullMeasurableSet B ν)
    (h : ∀ᵐ u ∂p.law.map fun ω => above (p.limit ω) s a, ∀ ρ, ∀ᵐ v ∂uniformSplitLaw 1, ((u, ρ), P661.limPath v u.2.2) ∉ B) :
    ∀ᵐ ω ∂p.law, ((above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))), pathAt (p.limit ω) (S48.sideAddress s a)) ∉ B := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hC Ω p hp hm s a
  have hf := finite_split
  set ρ := p.law.map fun ω => (above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))) with hρ
  have hρf : IsFiniteMeasure ρ := inferInstance
  let g : ((Above a.length × ℝ) × CornerPath) → (Above a.length × ℝ) × S12.SidePath := fun q => (q.1, P661.limPath q.2 q.1.1.2.2)
  have mg : Measurable g := measurable_fst.prodMk (limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd))
  have h1 : ∀ᵐ y ∂(ρ.prod (uniformSplitLaw 1)).map g, y ∉ B := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [Measure.map_apply₀ mg.aemeasurable (hB _)]
    refine measure_eq_zero_iff_ae_notMem.2 (ae_swap ((hB ((ρ.prod (uniformSplitLaw 1)).map g)).preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) ?_)
    have h2 := a4.ae_le (Measure.quasiMeasurePreserving_fst.ae h)
    filter_upwards [h2] with r hr using hr r.2
  exact ae_of_ae_map ((a1.prodMk a2).prodMk a3) (a5.ae_le h1)

/-- The callers above a miss almost every level. -/
theorem above_miss (hC : ChainLaw) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law] (hp : P965.Extraction p) (hm : HasMosaicLimits p) (s : Bool) (a : List ℕ) :
    ∀ᵐ u ∂p.law.map fun ω => above (p.limit ω) s a, ∀ i, Miss (u.1 i) := by
  obtain ⟨a1, -, -, -, -⟩ := hC Ω p hp hm s a
  refine ae_all_iff.2 fun i => ?_
  have m1 : Measurable fun u : Above a.length => u.1 i := (measurable_pi_apply i).comp measurable_fst
  have h1 : ∀ c : ℝ, ∀ᵐ u ∂p.law.map fun ω => above (p.limit ω) s a, ¬ Hit c (u.1 i) := fun c => by
    have hn : NullMeasurableSet {u : Above a.length | Hit c (u.1 i)} (p.law.map fun ω => above (p.limit ω) s a) :=
      (hit_null c ((p.law.map fun ω => above (p.limit ω) s a).map fun u => u.1 i)).preimage ⟨m1, Measure.AbsolutelyContinuous.rfl⟩
    refine (measure_eq_zero_iff_ae_notMem (s := {u : Above a.length | Hit c (u.1 i)})).1 ?_
    rw [Measure.map_apply₀ a1 hn]
    exact measure_eq_zero_iff_ae_notMem.2 (caller_miss hC hp hm (S48.sideAddress s (a.take i)) c)
  have : IsFiniteMeasure (p.law.map fun ω => above (p.limit ω) s a) := inferInstance
  filter_upwards [P2219.swap m1 h1] with u hu
  filter_upwards [hu, ae_ne ((side (u.1 i) 0).val 0), ae_ne ((side (u.1 i) 1).val 0)] with c h2 h3 h4 k t ht hv
  rcases eq_or_lt_of_le (zero_le (a := t)) with e | e
  · subst e
    have h5 : (side (u.1 i) k).val 0 = c := hv.elim id fun h => by rwa [leftLim_zero] at h
    fin_cases k
    · exact h3 h5.symm
    · exact h4 h5.symm
  · exact h2 ⟨t, ⟨e, ht⟩, k, hv⟩

/-- The paths and sources above the caller a of the side s. -/
def upPath (L : PrimaryLimit) (s : Bool) (a : List ℕ) (i : ℕ) : S12.SidePath := pathAt L (S48.sideAddress s (a.take i))
def upSrc (L : PrimaryLimit) (s : Bool) (a : List ℕ) (i : ℕ) : ℝ := L.sources (Encodable.encode (S48.sideAddress s (a.take i)))

/-- What is used of a sample: no bridge lands at a lost place, and no side takes the value after a jump before this jump. -/
structure Clean (L : PrimaryLimit) : Prop where
  fall : ∀ s a, ¬ Fall a.length (upPath L s a) (upSrc L s a) (pathAt L (S48.sideAddress s a)) (L.sources (Encodable.encode (S48.sideAddress s a)))
  again : ∀ s a, ¬ Again (pathAt L (S48.sideAddress s a))

theorem clean_ae (hC : ChainLaw) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law] (hp : P965.Extraction p) (hm : HasMosaicLimits p) : ∀ᵐ ω ∂p.law, Clean (p.limit ω) := by
  have h1 : ∀ᵐ ω ∂p.law, ∀ s a, ¬ Fall a.length (upPath (p.limit ω) s a) (upSrc (p.limit ω) s a) (pathAt (p.limit ω) (S48.sideAddress s a)) ((p.limit ω).sources (Encodable.encode (S48.sideAddress s a))) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun a => ?_
    let W : (Above a.length × ℝ) × S12.SidePath → ℕ → S12.SidePath := fun x i => if h : i < a.length then x.1.1.1 ⟨i, h⟩ else x.2
    let R : (Above a.length × ℝ) × S12.SidePath → ℕ → ℝ := fun x i => if h : i < a.length then x.1.1.2.1 ⟨i, h⟩ else x.1.2
    have mW : ∀ i, Measurable fun x => W x i := fun i => by
      by_cases h : i < a.length
      · simp only [W, dite_eq_left h]; exact (measurable_pi_apply _).comp measurable_fst.fst.fst
      · simp only [W, dite_eq_right h]; exact measurable_snd
    have mR : ∀ i, Measurable fun x => R x i := fun i => by
      by_cases h : i < a.length
      · simp only [R, dite_eq_left h]; exact (measurable_pi_apply _).comp measurable_fst.fst.snd.fst
      · simp only [R, dite_eq_right h]; exact measurable_fst.snd
    have key := caller_ae hC hp hm s a (B := {x | Fall a.length (W x) (R x) x.2 x.1.2}) (fun ν _ => fall_null ν mW mR measurable_snd measurable_fst.snd _) ?_
    · filter_upwards [key] with ω hω
      have e1 : W ((above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))), pathAt (p.limit ω) (S48.sideAddress s a)) = upPath (p.limit ω) s a := by
        funext i
        by_cases h : i < a.length
        · simp only [W, dite_eq_left h]; rfl
        · simp only [W, dite_eq_right h, upPath, List.take_of_length_le (not_lt.1 h)]
      have e2 : R ((above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))), pathAt (p.limit ω) (S48.sideAddress s a)) = upSrc (p.limit ω) s a := by
        funext i
        by_cases h : i < a.length
        · simp only [R, dite_eq_left h]; rfl
        · simp only [R, dite_eq_right h, upSrc, List.take_of_length_le (not_lt.1 h)]
      rw [← e1, ← e2]; exact hω
    · filter_upwards [above_miss hC hp hm s a] with u hu ρ
      -- the functions depend on the path only behind n; there they are not read
      have cong : ∀ (w w' : ℕ → S12.SidePath) (r r' : ℕ → ℝ) (t c) (n : ℕ), (∀ i < n, w i = w' i) → (∀ i < n, r i = r' i) → ∀ x, Lost w r t c n x → Lost w' r' t c n x := by
        intro w w' r r' t c n
        induction n with
        | zero => exact fun _ _ _ h => h
        | succ n ih =>
          intro h1 h2 x h
          unfold Lost at h ⊢
          rw [← h1 n (by omega), ← h2 n (by omega)]
          exact h.imp_right fun h => h.imp_right fun h => h.imp_right (ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) _)
      let w₀ : ℕ → S12.SidePath := fun i => if h : i < a.length then u.1 ⟨i, h⟩ else pathAt (p.limit (Classical.choice (nonempty_of_isProbabilityMeasure p.law))) []
      let r₀ : ℕ → ℝ := fun i => if h : i < a.length then u.2.1 ⟨i, h⟩ else 0
      filter_upwards [split_fall (n := a.length) (w := w₀) (r := r₀) (fun i hi => by simp only [w₀, dite_eq_left hi]; exact hu _) ρ u.2.2] with v hv
      rintro ⟨τ, q, y, b1, b2, b3⟩
      refine hv ⟨τ, q, y, b1, b2, b3.imp_right (cong _ _ _ _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) _)⟩
      · simp only [W, w₀, dite_eq_left hi]
      · simp only [R, r₀, dite_eq_left hi]
  have h2 : ∀ᵐ ω ∂p.law, ∀ s a, ¬ Again (pathAt (p.limit ω) (S48.sideAddress s a)) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun a => ?_
    exact caller_ae hC hp hm s a (B := {x | Again x.2}) (fun ν _ => (again_null (ν.map Prod.snd)).preimage ⟨measurable_snd, Measure.AbsolutelyContinuous.rfl⟩) (.of_forall fun u ρ => split_twin u.2.2)
  filter_upwards [h1, h2] with ω a b using ⟨a, b⟩

/-- **Almost every sample is clean.** -/
theorem clean_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Clean (x.primary.limit ω) := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hprob : IsProbabilityMeasure x.primary.law := by
    rcases hp with h | ⟨n, h⟩
    exacts [(P964.ext_raw hT hF ⟨h, hm⟩).prob, (P964.ext_exact hT hF h).prob]
  exact clean_ae (P1679.Gap6_of hT hF P1678.Gap5_of) hp hm

end CriticalFK.P2262
#print axioms CriticalFK.P2262.clean_of
