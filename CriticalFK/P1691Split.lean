import CriticalFK.P1691Hole
import CriticalFK.P1691Read
import CriticalFK.P1160Mass

/-! P1691: the exact size against the free pair, for the walk on one side and any reading of the other side. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1691
open I01 S03 S48 P659 P1160 P910

/-- The two tapes from the tape of the walk side and the other one. -/
def join (s : Bool) (y x : Seeds) : Bool → Seeds := fun t => if t = s then x else y

theorem join_measurable (s : Bool) : Measurable fun p : Seeds × Seeds => join s p.1 p.2 := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold join
  split_ifs
  · exact measurable_snd
  · exact measurable_fst

theorem tapes_split (s : Bool) : (seedsLaw.prod seedsLaw).map (fun p => join s p.1 p.2) = twoTapes := by
  have p : IsProbabilityMeasure seedsLaw := seeds_probability
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [Measure.map_apply (join_measurable s) (.univ_pi hA)]
  have e : (fun p : Seeds × Seeds => join s p.1 p.2) ⁻¹' Set.pi univ A = A (!s) ×ˢ A s := by
    ext ⟨y, x⟩; cases s <;> simp [join, and_comm]
  rw [e, Measure.prod_prod]
  cases s <;> simp [mul_comm]

/-- Compare two events by the walk side alone. -/
theorem compare {R D : Type} [MeasurableSpace R] [Countable R] [DiscreteMeasurableSpace R] [MeasurableSpace D] [Countable D]
    [DiscreteMeasurableSpace D] (α : Measure R) (β : Measure D) [SFinite α] [SFinite β] (s : Bool) {E F : Set ((R × D) × (Bool → Seeds))}
    (mE : MeasurableSet E) (mF : MeasurableSet F) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ r y, (β.prod seedsLaw) {p | ((r, p.1), join s y p.2) ∈ E} ≤ M * (β.prod seedsLaw) {p | ((r, p.1), join s y p.2) ∈ F}) :
    ((α.prod β).prod twoTapes) E ≤ M * ((α.prod β).prod twoTapes) F := by
  have pr : IsProbabilityMeasure seedsLaw := seeds_probability
  have key : ∀ {E : Set ((R × D) × (Bool → Seeds))}, MeasurableSet E → ((α.prod β).prod twoTapes) E =
      ∫⁻ r, ∫⁻ y, (β.prod seedsLaw) {p | ((r, p.1), join s y p.2) ∈ E} ∂seedsLaw ∂α := by
    intro E mE
    have mj := join_measurable s
    have m1 : ∀ q : R × D, MeasurableSet {p : Seeds × Seeds | (q, join s p.1 p.2) ∈ E} := fun q => (measurable_const.prodMk mj) mE
    rw [Measure.prod_apply mE]
    have e1 : ∀ q : R × D, twoTapes (Prod.mk q ⁻¹' E) = ∫⁻ y, seedsLaw {x | (q, join s y x) ∈ E} ∂seedsLaw := fun q => by
      rw [← tapes_split s, Measure.map_apply mj (measurable_prodMk_left mE)]
      exact Measure.prod_apply (m1 q)
    simp only [e1]
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun r => ?_
    have m2 : MeasurableSet {t : D × (Seeds × Seeds) | ((r, t.1), join s t.2.1 t.2.2) ∈ E} :=
      ((measurable_const.prodMk measurable_fst).prodMk (mj.comp measurable_snd)) mE
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y => ?_
      have m3 : MeasurableSet {p : D × Seeds | ((r, p.1), join s y p.2) ∈ E} :=
        ((measurable_const.prodMk measurable_fst).prodMk (mj.comp (measurable_const.prodMk measurable_snd))) mE
      rw [Measure.prod_apply m3]
      rfl
    · refine Measurable.aemeasurable (measurable_from_prod_countable_right fun d => ?_)
      exact measurable_measure_prodMk_left (m1 (r, d))
  rw [key mE, key mF, ← lintegral_const_mul' _ _ hM]
  refine lintegral_mono fun r => ?_
  rw [← lintegral_const_mul' _ _ hM]
  exact lintegral_mono fun y => h r y

/-- The same for the ring fillings; the walk side is the blue or the red disk. -/
theorem ring_blue (k l : ℕ) : ringFillings k l =
    (((ringWordLaw k l).prod (criticalDisk l)).prod (criticalDisk k)).map (fun z => (z.1.1, (z.2, z.1.2))) := by
  have : SFinite (ringWordLaw k l) := by unfold ringWordLaw; infer_instance
  refine Measure.ext_of_singleton fun ⟨r, D, e⟩ => ?_
  rw [Measure.map_apply .of_discrete .of_discrete,
    show (fun z : (RingWord k l × Disk l) × Disk k => (z.1.1, (z.2, z.1.2))) ⁻¹' {(r, D, e)} = ({r} ×ˢ {e}) ×ˢ {D} by
      ext ⟨⟨a, b⟩, c⟩; simp [and_comm, and_assoc],
    show ({(r, D, e)} : Set (RingWord k l × (Disk k × Disk l))) = {r} ×ˢ ({D} ×ˢ {e}) by ext ⟨a, b, c⟩; simp,
    ringFillings, independentDisks, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  ring

theorem ring_red (k l : ℕ) : ringFillings k l =
    (((ringWordLaw k l).prod (criticalDisk k)).prod (criticalDisk l)).map (fun z => (z.1.1, (z.1.2, z.2))) := by
  have : SFinite (ringWordLaw k l) := by unfold ringWordLaw; infer_instance
  refine Measure.ext_of_singleton fun ⟨r, D, e⟩ => ?_
  rw [Measure.map_apply .of_discrete .of_discrete,
    show (fun z : (RingWord k l × Disk k) × Disk l => (z.1.1, (z.1.2, z.2))) ⁻¹' {(r, D, e)} = ({r} ×ˢ {D}) ×ˢ {e} by
      ext ⟨⟨a, b⟩, c⟩; simp [and_assoc],
    show ({(r, D, e)} : Set (RingWord k l × (Disk k × Disk l))) = {r} ×ˢ ({D} ×ˢ {e}) by ext ⟨a, b, c⟩; simp,
    ringFillings, independentDisks, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  ring

theorem fan_map (k : ℕ) : fanLaw k = ((criticalDisk k).prod seedsLaw).map (fun p => ((⟨k, p.1⟩, p.2) : FanInput)) := by
  have p : IsProbabilityMeasure seedsLaw := seeds_probability
  have h := Measure.map_prod_map (criticalDisk k) seedsLaw (measurable_of_countable (Sigma.mk k : Disk k → S08.Filling)) measurable_id
  rw [Measure.map_id] at h
  exact h

/-- Compare two events of code and tapes at given perimeters by the walk side alone. -/
theorem ring_compare (s : Bool) (k l : ℕ) {E F : Set (P191.CutCode × (Bool → Seeds))} (mE : MeasurableSet E) (mF : MeasurableSet F)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ (q : RingWord k l × (Disk k × Disk l)) y, ∃ A B : Set FanInput, MeasurableSet A ∧ MeasurableSet B ∧
      fanLaw (codeDisk ⟨(k, l), q⟩ s).1 A ≤ M * fanLaw (codeDisk ⟨(k, l), q⟩ s).1 B ∧
      ∀ (q' : RingWord k l × (Disk k × Disk l)) x, q'.1 = q.1 → codeDisk ⟨(k, l), q'⟩ (!s) = codeDisk ⟨(k, l), q⟩ (!s) →
        ((⟨(k, l), q'⟩, join s y x) ∈ E → (codeDisk ⟨(k, l), q'⟩ s, x) ∈ A) ∧
        ((codeDisk ⟨(k, l), q'⟩ s, x) ∈ B → (⟨(k, l), q'⟩, join s y x) ∈ F)) :
    ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ E} ≤
      M * ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ F} := by
  have p : IsProbabilityMeasure seedsLaw := seeds_probability
  have sr : SFinite (ringWordLaw k l) := by unfold ringWordLaw; infer_instance
  have mc : Measurable fun z : (RingWord k l × (Disk k × Disk l)) × (Bool → Seeds) => ((⟨(k, l), z.1⟩, z.2) : P191.CutCode × (Bool → Seeds)) :=
    ((measurable_of_countable (fun q : RingWord k l × (Disk k × Disk l) => (⟨(k, l), q⟩ : P191.CutCode))).comp measurable_fst).prodMk measurable_snd
  have core : ∀ {R : Type} [MeasurableSpace R] [Countable R] [DiscreteMeasurableSpace R] (α : Measure R) [SFinite α] (n : ℕ)
      (g : R × Disk n → RingWord k l × (Disk k × Disk l)), ringFillings k l = (α.prod (criticalDisk n)).map g →
      (∀ r D D', (g (r, D)).1 = (g (r, D')).1 ∧ codeDisk ⟨(k, l), g (r, D)⟩ (!s) = codeDisk ⟨(k, l), g (r, D')⟩ (!s)) →
      (∀ r D, codeDisk ⟨(k, l), g (r, D)⟩ s = ⟨n, D⟩) → 
      ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ E} ≤
        M * ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ F} := by
    intro R _ _ _ α _ n g hg hg1 hg2
    have mg : Measurable g := measurable_of_countable _
    have e : (ringFillings k l).prod twoTapes = ((α.prod (criticalDisk n)).prod twoTapes).map (Prod.map g id) := by
      rw [hg, ← Measure.map_prod_map _ _ mg measurable_id, Measure.map_id]
    have mgi : Measurable (Prod.map g (id : (Bool → Seeds) → _)) := mg.prodMap measurable_id
    have mE' : MeasurableSet {z : (RingWord k l × (Disk k × Disk l)) × (Bool → Seeds) | ((⟨(k, l), z.1⟩, z.2) : P191.CutCode × (Bool → Seeds)) ∈ E} := mc mE
    have mF' : MeasurableSet {z : (RingWord k l × (Disk k × Disk l)) × (Bool → Seeds) | ((⟨(k, l), z.1⟩, z.2) : P191.CutCode × (Bool → Seeds)) ∈ F} := mc mF
    rw [e, Measure.map_apply mgi mE', Measure.map_apply mgi mF']
    refine compare α (criticalDisk n) s (mgi (mc mE)) (mgi (mc mF)) hM fun r y => ?_
    have hn : Nonempty (Disk n) := nonempty_of_isProbabilityMeasure (criticalDisk n)
    obtain ⟨A, B, mA, mB, h1, h2⟩ := h (g (r, hn.some)) y
    rw [hg2] at h1
    have mf : Measurable fun p : Disk n × Seeds => ((⟨n, p.1⟩, p.2) : FanInput) :=
      ((measurable_of_countable (Sigma.mk n : Disk n → S08.Filling)).comp measurable_fst).prodMk measurable_snd
    rw [fan_map, Measure.map_apply mf mA, Measure.map_apply mf mB] at h1
    refine (measure_mono fun p hp => ?_).trans (h1.trans (mul_le_mul_right (measure_mono fun p hp => ?_) _))
    · have := (h2 (g (r, p.1)) p.2 (hg1 _ _ _).1 (hg1 _ _ _).2).1 hp
      rwa [hg2] at this
    · refine (h2 (g (r, p.1)) p.2 (hg1 _ _ _).1 (hg1 _ _ _).2).2 ?_
      rw [hg2]; exact hp
  cases s with
  | false => exact core ((ringWordLaw k l).prod (criticalDisk l)) k _ (ring_blue k l) (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl
  | true => exact core ((ringWordLaw k l).prod (criticalDisk k)) l _ (ring_red k l) (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl

/-- From given perimeters to the mixed pair. -/
theorem code_compare (P : ℝ) {E F : Set (P191.CutCode × (Bool → Seeds))} (mE : MeasurableSet E) (mF : MeasurableSet F) {c K : ℝ≥0∞}
    (h : ∀ k l, c * ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ E} ≤
      K * ((ringFillings k l).prod twoTapes) {z | (⟨(k, l), z.1⟩, z.2) ∈ F}) :
    c * ((mixedCode P).prod twoTapes) E ≤ K * ((mixedCode P).prod twoTapes) F := by
  have p : IsProbabilityMeasure seedsLaw := seeds_probability
  let w : ℕ × ℕ → ℝ≥0∞ := fun p => if 0 < p.1 ∧ S03.centralWindow p.1 p.2 then ENNReal.ofReal (I01.perimeterDensity P p.1 * S03.ringKernel p.1 p.2) else 0
  let ν : ℕ × ℕ → Measure P191.CutCode := fun p => (S03.ringFillings p.1 p.2).map (Sigma.mk p)
  have sp : ∀ p, SFinite (ν p) := fun p => by
    have := (P660.ring_law.2.2.2 p.1 p.2).1
    dsimp only [ν]; infer_instance
  have e0 : mixedCode P = S09.normalizedFinite (Measure.sum fun p => w p • ν p) := by
    unfold mixedCode; congr 2; funext p; dsimp only [w, ν]; split_ifs <;> simp
  let Z := ((Measure.sum fun p => w p • ν p) univ)⁻¹
  have key : ∀ {E : Set (P191.CutCode × (Bool → Seeds))}, MeasurableSet E → ((mixedCode P).prod twoTapes) E =
      Z * ∑' p : ℕ × ℕ, w p * ((ringFillings p.1 p.2).prod twoTapes) {z | (⟨p, z.1⟩, z.2) ∈ E} := by
    intro E mE
    have sf : SFinite (Measure.sum fun p => w p • ν p) := inferInstance
    rw [e0, S09.normalizedFinite, Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul, Measure.prod_sum_left, Measure.sum_apply _ mE]
    congr 1
    refine tsum_congr fun p => ?_
    have mc : Measurable (fun q => ⟨p, q⟩ : RingWord p.1 p.2 × (Disk p.1 × Disk p.2) → P191.CutCode) := measurable_of_countable _
    have := (P660.ring_law.2.2.2 p.1 p.2).1
    rw [Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul]
    congr 1
    have h := Measure.map_prod_map (ringFillings p.1 p.2) twoTapes mc measurable_id
    rw [Measure.map_id] at h
    dsimp only [ν]
    rw [h, Measure.map_apply (mc.prodMap measurable_id) mE]
    rfl
  rw [key mE, key mF, mul_left_comm, mul_left_comm K]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun p => ?_)
  rw [mul_left_comm, mul_left_comm K]
  exact mul_le_mul_right (h p.1 p.2) _

end CriticalFK.P1691
