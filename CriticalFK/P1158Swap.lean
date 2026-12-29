import CriticalFK.P1158Integral

/-! P1158: the exchange of the filling for the law of the pair. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open I01 P594 S03

/-- The points used for the sum: one sample for every cut code. -/
abbrev Codes (P : ℝ) := {c : P191.CutCode // ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c}
def rep {P : ℝ} (c : Codes P) : PalmSample := c.2.choose
theorem rep_weight {P : ℝ} (c : Codes P) : palmWeight P (rep c) ≠ 0 := c.2.choose_spec.1
theorem rep_code {P : ℝ} (c : Codes P) : P659.readCode (rep c) = c.1 := c.2.choose_spec.2

def total (l : S12.Address) (J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞) (a : S08.Filling → ℕ → ℝ≥0∞)
    (x : PalmSample) : ℝ≥0∞ := ∑' q : Core x, ∑' v, part l J ⟨x,q⟩ v * a q.1.1 v

/-- R relates points with the same outside; what the exchange of the filling needs. -/
structure Swap (P : ℝ) (l : S12.Address) (J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞) (R : Pt → Pt → Prop) :
    Prop where
  symm : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  unique : ∀ {x} {q q' : Core x}, R ⟨x,q⟩ ⟨x,q'⟩ → q.1.1 = q'.1.1 → q = q'
  code : ∀ {a b}, palmWeight P a.1 ≠ 0 → palmWeight P b.1 ≠ 0 → R a b → fillOf a = fillOf b →
    P659.readCode a.1 = P659.readCode b.1
  part : ∀ {a b}, R a b → part l J a = part l J b
  fibre : ∀ (a : Pt) (y : PalmSample), palmWeight P a.1 ≠ 0 → palmWeight P y ≠ 0 →
    P659.readCode a.1 = P659.readCode y → (∃ v, P1158.part l J a v ≠ 0) →
      ∃ q : Core y, R a ⟨y,q⟩ ∧ q.1.1 = fillOf a
  refill : ∀ a : Pt, palmWeight P a.1 ≠ 0 → (∃ v, P1158.part l J a v ≠ 0) → ∀ F : Disk (fillOf a).1,
    ∃ b : Pt, palmWeight P b.1 ≠ 0 ∧ R a b ∧ fillOf b = ⟨(fillOf a).1,F⟩ ∧
      S48.mixedCode P {P659.readCode b.1} * P480.fWeight (fillOf a) =
        S48.mixedCode P {P659.readCode a.1} * P480.fWeight ⟨(fillOf a).1,F⟩

variable {P : ℝ} {l : S12.Address} {J : PalmSample × MosaicMarks → ℕ → ℝ≥0∞} {R : Pt → Pt → Prop}

/-- The total over the disks depends on the cut code only. -/
theorem total_same (H : Swap P l J R) (a : S08.Filling → ℕ → ℝ≥0∞) {x y : PalmSample}
    (hx : palmWeight P x ≠ 0) (hy : palmWeight P y ≠ 0) (hxy : P659.readCode x = P659.readCode y) :
    total l J a x = total l J a y := by
  have nz : ∀ (z : Pt), ∑' v, part l J z v * a (fillOf z) v ≠ 0 → ∃ v, part l J z v ≠ 0 := by
    intro z h
    by_contra hn
    push Not at hn
    exact h (by simp [hn])
  have pick : ∀ q : Core y, ∑' v, part l J ⟨y,q⟩ v * a q.1.1 v ≠ 0 → ∃ q' : Core x,
      R ⟨y,q⟩ ⟨x,q'⟩ ∧ q'.1.1 = q.1.1 := fun q h => H.fibre ⟨y,q⟩ x hy hx hxy.symm (nz ⟨y,q⟩ h)
  let i : Function.support (fun q : Core y => ∑' v, part l J ⟨y,q⟩ v * a q.1.1 v) → Core x :=
    fun q => (pick q.1 q.2).choose
  have hi : ∀ q, R ⟨y,q.1⟩ ⟨x,i q⟩ ∧ (i q).1.1 = q.1.1.1 := fun q => (pick q.1 q.2).choose_spec
  refine tsum_eq_tsum_of_ne_zero_bij i ?_ ?_ ?_
  · intro q q' h
    have h1 := hi q
    have h2 := hi q'
    rw [h] at h1
    exact Subtype.ext (H.unique (H.trans h1.1 (H.symm h2.1)) (h1.2.symm.trans h2.2))
  · intro q hq
    obtain ⟨q', h1, h2⟩ := H.fibre ⟨x,q⟩ y hx hy hxy (nz ⟨x,q⟩ hq)
    have h3 : ∑' v, part l J ⟨y,q'⟩ v * a q'.1.1 v ≠ 0 := by
      rw [← H.part h1, h2]; exact hq
    have h4 := hi ⟨q', h3⟩
    exact ⟨⟨q', h3⟩, H.unique (H.trans (H.symm h4.1) (H.symm h1)) (h4.2.trans h2)⟩
  · intro q
    rw [(hi q).2, ← H.part (hi q).1]

/-- One formula for both sides of the lemma. -/
theorem sum_formula (H : Swap P l J R) (hJ : ∀ v, Measurable fun w => J w v)
    (h0 : ∀ w v, J w v ≠ 0 → (finiteCaller w.1 l).isSome)
    (a : S08.Filling → ℕ → ℝ≥0∞) (b : PalmSample × MosaicMarks → ℕ → ℝ≥0∞)
    (hbm : ∀ v, Measurable fun w => b w v)
    (hb : ∀ w d, finiteCaller w.1 l = some d → b w = a d.disk.filling) :
    ∫⁻ w, ∑' v, J w v * b w v ∂(pairLaw P).prod mosaicMarkLaw =
      ∑' z : Σ c : Codes P, Core (rep c),
        S48.mixedCode P {z.1.1} * ∑' v, part l J ⟨rep z.1,z.2⟩ v * a z.2.1.1 v := by
  have hm : Measurable fun w => ∑' v, J w v * b w v := Measurable.tsum fun v => (hJ v).mul (hbm v)
  let κ : P191.CutCode → ℝ≥0∞ := fun c =>
    if h : ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c then total l J a (rep (P := P) ⟨c,h⟩) else 0
  have hT := code_sum (P := P) (g := fun x => ∫⁻ m, ∑' v, J (x,m) v * b (x,m) v ∂mosaicMarkLaw)
    hm.lintegral_prod_right' κ fun x hx => by
      have h : ∃ y, palmWeight P y ≠ 0 ∧ P659.readCode y = P659.readCode x := ⟨x, hx, rfl⟩
      rw [tape_split l J hJ h0 a b hb x]
      change total l J a x = dite _ _ _
      rw [dite_eq_left h]
      exact total_same H a hx (rep_weight _) (rep_code (P := P) ⟨_,h⟩).symm
  have hs : ∑' c, S48.mixedCode P {c} * κ c = ∑' c : Codes P, S48.mixedCode P {c.1} * total l J a (rep c) := by
    symm
    refine (tsum_congr fun c : Codes P => ?_).trans (tsum_subtype_eq_of_support_subset
      (s := {c | ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c}) ?_)
    · have hc : ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c.1 := c.2
      have h1 : κ c.1 = total l J a (rep c) := dite_eq_left hc
      rw [h1]
    · intro c hc
      by_contra hn
      have hn' : ¬ ∃ x, palmWeight P x ≠ 0 ∧ P659.readCode x = c := hn
      have h1 : κ c = 0 := dite_eq_right hn'
      exact hc (by simp [h1])
  rw [lintegral_prod _ hm.aemeasurable, hT, hs]
  refine Eq.trans (tsum_congr fun c => ?_) (ENNReal.tsum_sigma' _).symm
  exact ENNReal.tsum_mul_left.symm

/-- One hole: the volume may be drawn again. -/
theorem hole_sum (H : Swap P l J R) (hJ : ∀ v, Measurable fun w => J w v)
    (h0 : ∀ w v, J w v ≠ 0 → (finiteCaller w.1 l).isSome) :
    ∫⁻ w, J w (diskSize l w.1) ∂(pairLaw P).prod mosaicMarkLaw =
      ∫⁻ w, ∑' v : ℕ, J w v * volumeLaw (diskPerimeter l w.1) {(v : ℤ)} ∂(pairLaw P).prod mosaicMarkLaw := by
  have e1 := sum_formula H hJ h0 (fun F v => if v = diskVolume F.2 then 1 else 0)
    (fun w v => if v = diskSize l w.1 then 1 else 0)
    (fun v => (measurable_of_countable (fun n : ℕ => if v = n then (1 : ℝ≥0∞) else 0)).comp
      ((P1157.diskSize_measurable l).comp measurable_fst))
    (fun w d hd => by funext v; simp [diskSize, hd])
  have e2 := sum_formula H hJ h0 (fun F v => volumeLaw F.1 {(v : ℤ)})
    (fun w v => volumeLaw (diskPerimeter l w.1) {(v : ℤ)})
    (fun v => (measurable_of_countable (fun n : ℕ => volumeLaw n {(v : ℤ)})).comp
      ((P1157.diskPerimeter_measurable l).comp measurable_fst))
    (fun w d hd => by funext v; simp [diskPerimeter, hd])
  have one : ∀ (g : ℕ → ℝ≥0∞) (n : ℕ), ∑' v, g v * (if v = n then 1 else 0) = g n := fun g n => by
    rw [tsum_eq_single n fun v hv => by rw [ite_eq_right hv, mul_zero], ite_eq_left rfl, mul_one]
  simp only [one] at e1
  rw [e1, e2]
  refine swap_sum (Z := Σ c : Codes P, Core (rep c)) (fun z => S48.mixedCode P {z.1.1}) (fun z => z.2.1.1)
    (fun z z' => R ⟨rep z.1,z.2⟩ ⟨rep z'.1,z'.2⟩)
    (fun z => part l J ⟨rep z.1,z.2⟩) H.symm H.trans ?_ H.part ?_ P480.Z_ne_zero P480.Z_ne_top
  · rintro ⟨c, q⟩ ⟨c', q'⟩ h1 h2
    obtain rfl : c = c' := Subtype.ext ((rep_code c).symm.trans
      ((H.code (rep_weight c) (rep_weight c') h1 h2).trans (rep_code c')))
    exact congrArg _ (H.unique h1 h2)
  · rintro ⟨c, q⟩ hv F
    obtain ⟨⟨y, qy⟩, h1, h2, h3, h4⟩ := H.refill ⟨rep c,q⟩ (rep_weight c) hv F
    let c' : Codes P := ⟨P659.readCode y, y, h1, rfl⟩
    obtain ⟨q', h5, h6⟩ := H.fibre ⟨y,qy⟩ (rep c') h1 (rep_weight c') (rep_code c').symm
      (by rw [← H.part h2]; exact hv)
    refine ⟨⟨c',q'⟩, H.trans h2 h5, h6.trans h3, ?_⟩
    rw [rep_code c] at h4
    exact h4

end CriticalFK.P1158
