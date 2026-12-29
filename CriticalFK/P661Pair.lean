import CriticalFK.P661Chain

/-! P661: the law of the pair of fans, and the source number at `a` in one of the two fans: it is independent of the length, the bit, the
other fan and everything above `a`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P661
open S48

theorem Free.prod {W Z α : Type*} [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace α] {ρ : Measure W} [SFinite ρ]
    {ν : Measure Z} [SFinite ν] {X : Z → α} {t : Z → ℝ} (h : Free ν X t) (hX : Measurable X) (ht : Measurable t) :
    Free (ρ.prod ν) (fun p : W × Z => (p.1, X p.2)) (fun p => t p.2) := by
  intro C B hC hB
  have m1 : Measurable fun p : W × Z => (p.1, X p.2) := measurable_fst.prodMk (hX.comp measurable_snd)
  have m2 : Measurable fun p : W × Z => t p.2 := ht.comp measurable_snd
  rw [Measure.prod_apply ((m1 hC).inter (m2 hB)), Measure.prod_apply (m1 hC), ← lintegral_mul_const _
    (measurable_measure_prodMk_left (m1 hC))]
  refine lintegral_congr fun w => ?_
  exact h (Prod.mk w ⁻¹' C) B (measurable_prodMk_left hC) hB

/-- Two independent copies, in the order `(other side, side s)`. -/
theorem pi_two {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] (s : Bool) :
    (Measure.pi fun _ : Bool => ν).map (fun f => (f (!s), f s)) = ν.prod ν := by
  have hm : Measurable fun f : Bool → Z => (f (!s), f s) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hm (hA.prod hB)]
  have e : (fun f : Bool → Z => (f (!s), f s)) ⁻¹' A ×ˢ B = univ.pi fun b => if b = s then B else A := by
    ext f
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ b
      split_ifs with hb
      · exact hb ▸ h2
      · have : b = !s := by cases b <;> cases s <;> simp_all
        exact this ▸ h1
    · intro h
      exact ⟨by simpa using h (!s), by simpa using h s⟩
  rw [e, Measure.pi_pi, Fintype.prod_bool]
  cases s <;> simp [mul_comm]

instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What lies above `a` on the side `s`, with the length, the bit and the whole other side. -/
def aboveAll (Φ : FanSpace T Z) (s : Bool) (a : List ℕ) (p : Bool × ℝ × (Bool → Z)) :
    ((Bool × ℝ) × Z) × ((LoopDisk × (Off a → ℝ)) × ({b : List ℕ // b <+: a ∧ b.length < a.length} → Ω)) :=
  (((p.1, p.2.1), p.2.2 (!s)), above Φ a a.length (p.2.2 s))

theorem aboveAll_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (s : Bool) (a : List ℕ) : Measurable (aboveAll Φ s a) :=
  ((measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply _).comp measurable_snd.snd)).prodMk
    ((above_measurable h a _).comp ((measurable_pi_apply _).comp measurable_snd.snd))

/-- **The source number is free in the pair.** -/
theorem free_pair [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) {m : Measure ℝ} [IsProbabilityMeasure m]
    (s : Bool) (a : List ℕ) :
    Free (fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law))) (aboveAll Φ s a) (fun p => Φ.marks (p.2.2 s) a 0) := by
  have := h.2.2.2.1
  have hX := above_measurable h a a.length
  have ht := mark_measurable h a 0
  have h1 := (free_above h a a.length le_rfl).prod (ρ := (fairBit.prod m).prod Φ.law) hX ht
  let g : Bool × ℝ × (Bool → Z) → ((Bool × ℝ) × Z) × Z := fun p => (((p.1, p.2.1), p.2.2 (!s)), p.2.2 s)
  have hg : Measurable g := ((measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply _).comp measurable_snd.snd)).prodMk
    ((measurable_pi_apply _).comp measurable_snd.snd)
  have e : (fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law))).map g = ((fairBit.prod m).prod Φ.law).prod Φ.law := by
    have hq : Measurable fun f : Bool → Z => (f (!s), f s) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [← (measurePreserving_prodAssoc (fairBit.prod m) Φ.law Φ.law).symm.map_eq, ← pi_two Φ.law s,
      ← (measurePreserving_prodAssoc fairBit m (Measure.pi fun _ : Bool => Φ.law)).map_eq]
    rw [show (fairBit.prod m).prod ((Measure.pi fun _ : Bool => Φ.law).map fun f => (f (!s), f s)) =
      ((fairBit.prod m).prod (Measure.pi fun _ : Bool => Φ.law)).map (Prod.map id fun f => (f (!s), f s)) by
        rw [← Measure.map_prod_map _ _ measurable_id hq, Measure.map_id]]
    rw [Measure.map_map hg MeasurableEquiv.prodAssoc.measurable, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap hq)]
    rfl
  rw [← e] at h1
  refine (Free.of_map hg (measurable_fst.prodMk (hX.comp measurable_snd)) (ht.comp measurable_snd) h1).congr fun p => rfl

end CriticalFK.P661
