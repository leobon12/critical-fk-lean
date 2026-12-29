import CriticalFK.P1758Laws

/-! P1758: at a good place with a good added field the list of the ring has all properties needed; good is almost sure. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602 CriticalFK.P1761 CriticalFK.S15
open S10 (WallSample ValidSystem unmarked)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- Whole weight of the loops of a place. -/
def total (g : Shape) (ℓ : ST2.State × Loop → ℝ) (X : Place) : ℝ≥0∞ :=
  ∫⁻ l, loopWeight g ℓ X l ∂S08.loopCounting X.1.2

/-- What is needed of place and added field. -/
structure Fair (R : Reader) (Λ : Fld protoWindow × Loop → ℝ) (g : Shape) (ℓ : ST2.State × Loop → ℝ)
    (r : Place × WallSample) : Prop where
  right : ∀ p, Valid p → Right R Λ ℓ r p
  borel : Measurable ℓ
  single : Single r.1.1.2
  pos : ∀ i : Occurrence r.1.1.2, 0 < ℓ (r.1.1.1,occurrenceLoop i)
  few : ∀ ε : ℝ, 0 < ε → {i : Occurrence r.1.1.2 | ε < ℓ (r.1.1.1,occurrenceLoop i)}.Finite
  fin : total g ℓ r.1 ≠ ∞

variable {R : Reader} {Λ : Fld protoWindow × Loop → ℝ} {g : Shape} {ℓ : ST2.State × Loop → ℝ} {r : Place × WallSample}
  {p : Option GridCode}

theorem pos_iff (h : Fair R Λ g ℓ r) (hp : Valid p) (j : ℕ) :
    0 < lengthAt R Λ (near p (fieldsOf r)) j ↔ Present R (near p (fieldsOf r)) j := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    rw [lengthAt, ite_eq_right h2] at h1
    exact lt_irrefl _ h1
  · obtain ⟨i, -, e⟩ := (h.right p hp).there j h1
    have := h.pos i
    rw [e]; positivity

theorem listed_of (h : Fair R Λ g ℓ r) (hp : Valid p) :
    Listed (loopAt R (near p (fieldsOf r))) (lengthAt R Λ (near p (fieldsOf r))) :=
  ⟨fun j hj => ((pos_iff h hp j).1 hj).2, fun j k hj hk e =>
    (h.right p hp).once j k ((pos_iff h hp j).1 hj) ((pos_iff h hp k).1 hk) e⟩

theorem mass_eq (h : Fair R Λ g ℓ r) (hp : Valid p) {j : ℕ} (hj : Present R (near p (fieldsOf r)) j) :
    ∃ i : Occurrence r.1.1.2, occurrenceLoop i = (loopAt R (near p (fieldsOf r)) j).map (move p) ∧
      mass g (label p) (lengthAt R Λ (near p (fieldsOf r))) j = loopWeight g ℓ r.1 (occurrenceLoop i) := by
  obtain ⟨i, h1, e⟩ := (h.right p hp).there j hj
  refine ⟨i, h1, ?_⟩
  rw [mass, ite_eq_left ((pos_iff h hp j).2 hj), e, mul_div_cancel_left₀ _ (by positivity : (2:ℝ) ^ label p ≠ 0)]
  rfl

theorem nice_of (h : Fair R Λ g ℓ r) (hm : ∃ j, 0 < lengthAt R Λ (near none (fieldsOf r)) j) :
    Nice g (lengthAt R Λ (near none (fieldsOf r))) := by
  set δ := near none (fieldsOf r) with hδ
  have hp : Valid none := trivial
  have hP : ∀ j, 0 < lengthAt R Λ δ j ↔ Present R δ j := pos_iff h hp
  let J := {j | 0 < lengthAt R Λ δ j}
  have hc : ∀ j : J, ∃ i : Occurrence r.1.1.2, occurrenceLoop i = (loopAt R δ j).map (move none) ∧
      mass g 0 (lengthAt R Λ δ) j = loopWeight g ℓ r.1 (occurrenceLoop i) := fun j => mass_eq h hp ((hP j).1 j.2)
  choose i hi hw using hc
  have hinj : Function.Injective i := fun j k e => by
    have e1 : (loopAt R δ j).map (move none) = (loopAt R δ k).map (move none) := by rw [← hi, ← hi, e]
    have e2 : loopAt R δ j = loopAt R δ k := by rw [← map_map_symm (move none) (loopAt R δ j), e1, map_map_symm]
    exact Subtype.ext ((h.right none hp).once j k ((hP j).1 j.2) ((hP k).1 k.2) (congrArg Loop.trace e2))
  have hl : ∀ j : J, lengthAt R Λ δ j = Real.exp r.1.2 * ℓ (r.1.1.1,occurrenceLoop (i j)) := fun j => by
    obtain ⟨i', h1, e⟩ := (h.right none hp).there j ((hP j).1 j.2)
    have : i' = i j := single_eq h.single (h1.trans (hi j).symm)
    rw [← this]
    simpa [label] using e
  constructor
  · have hs : (Function.support fun k => mass g 0 (lengthAt R Λ δ) k) ⊆ J := fun k hk => by
      by_contra h1; exact hk (mass_zero.2 h1)
    rw [← tsum_subtype_eq_of_support_subset hs, tsum_congr hw]
    refine ne_top_of_le_ne_top h.fin ((ENNReal.tsum_comp_le_tsum_of_injective hinj
      fun i => loopWeight g ℓ r.1 (occurrenceLoop i)).trans ?_)
    exact (counting_int (Γ := r.1.1.2) ((loopWeight_measurable g h.borel).comp (measurable_const.prodMk measurable_id))).ge
  · obtain ⟨j₀, h0⟩ := hm
    let F : Set J := {j | lengthAt R Λ δ j₀ ≤ lengthAt R Λ δ j}
    have hF : F.Finite := by
      refine Finite.of_injOn (f := i) (t := {i | lengthAt R Λ δ j₀ / (2 * Real.exp r.1.2) < ℓ (r.1.1.1,occurrenceLoop i)}) ?_
        hinj.injOn (h.few _ (by positivity))
      intro j hj
      have h1 : lengthAt R Λ δ j₀ ≤ lengthAt R Λ δ j := hj
      rw [hl j] at h1
      have h2 : 0 < Real.exp r.1.2 := Real.exp_pos _
      change lengthAt R Λ δ j₀ / (2 * Real.exp r.1.2) < ℓ (r.1.1.1,occurrenceLoop (i j))
      rw [div_lt_iff₀ (by positivity)]
      have := mul_pos h2 (h.pos (i j))
      nlinarith
    obtain ⟨k, hk, hmax⟩ := hF.exists_maximalFor (fun j : J => lengthAt R Λ δ j) F ⟨⟨j₀,h0⟩, (le_refl (lengthAt R Λ δ j₀) : lengthAt R Λ δ j₀ ≤ lengthAt R Λ δ j₀)⟩
    refine ⟨k, k.2, fun j => ?_⟩
    by_cases hj : lengthAt R Λ δ j₀ ≤ lengthAt R Λ δ j
    · rcases le_total (lengthAt R Λ δ j) (lengthAt R Λ δ k) with h1 | h1
      · exact h1
      · exact hmax (j := ⟨j, h0.trans_le hj⟩) hj h1
    · exact (not_le.1 hj).le.trans hk

theorem all_of (h : Fair R Λ g ℓ r) (hp : Valid p) {l : Loop} (hl : (r.1,l) ∈ Counted) (ht : l.trace ⊆ move p '' onSphere protoWindow) :
    ∃ j, Is (loopAt R) (lengthAt R Λ) p (fieldsOf r,l) j := by
  obtain ⟨i, hi⟩ : ∃ i : Occurrence r.1.1.2, occurrenceLoop i = l := counted_iff.1 hl
  subst hi
  obtain ⟨j, h1, h2⟩ := (h.right p hp).all i ht
  exact ⟨j, (pos_iff h hp j).2 h1, h2⟩

/-- The sum over the central loop of the event that it is the loop j. -/
theorem one_loop (h : Fair R Λ g ℓ r) (hp : Valid p) (j : ℕ) (A : Set Fields) {E : Set ((Place × Loop) × WallSample)}
    (hE : ∀ l, ((r.1,l),r.2) ∈ E ↔ fieldsOf r ∈ A ∧ Is (loopAt R) (lengthAt R Λ) p (fieldsOf r,l) j)
    (hm : Measurable fun l => E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((r.1,l),r.2)) :
    ∫⁻ l, E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((r.1,l),r.2) ∂S08.loopCounting r.1.1.2 =
      A.indicator (fun F => mass g (label p) (lengthAt R Λ (near p F)) j) (fieldsOf r) := by
  by_cases hA : fieldsOf r ∈ A
  · by_cases hj : 0 < lengthAt R Λ (near p (fieldsOf r)) j
    · obtain ⟨i, h1, h2⟩ := mass_eq h hp ((pos_iff h hp j).1 hj)
      rw [counting_one h.single i hm, indicator_of_mem hA, h2]
      · exact indicator_of_mem (show ((r.1,occurrenceLoop i),r.2) ∈ E from (hE _).2 ⟨hA, hj, h1⟩) _
      intro l hl
      exact indicator_of_notMem (fun hc => hl (((hE l).1 hc).2.2.trans h1.symm)) _
    · rw [indicator_of_mem hA, mass_zero.2 hj]
      refine (lintegral_congr fun l => ?_).trans lintegral_zero
      exact indicator_of_notMem (fun hc => hj ((hE l).1 hc).2.1) _
  · rw [indicator_of_notMem hA]
    refine (lintegral_congr fun l => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun hc => hA ((hE l).1 hc).1) _

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem total_ae {Z : Place → ℝ≥0∞} (hℓ : Measurable ℓ) (hZ : Measurable Z) (h : ChanceOf x g ℓ Z) (hx : IsSurface .free x) :
    ∀ᵐ X ∂placeLaw x, total g ℓ X ≠ ∞ := by
  have := placeLaw_prob hx
  have hW : Measurable (total g ℓ) :=
    Measurable.lintegral_kernel_prod_right' (κ := loopsOf) (loopWeight_measurable g hℓ)
  have h1 : (fun X => Z X * total g ℓ X) =ᵐ[placeLaw x] fun _ => 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hZ.mul hW) measurable_const fun A hA _ => ?_
    have h2 := h (Prod.fst ⁻¹' A) (measurable_fst hA)
    rw [setLIntegral_one, ← lintegral_indicator hA, placeLaw,
      Measure.map_apply (show Measurable (targetHeight x) from (centred_measurable hx).fst) hA]
    refine Eq.trans (lintegral_congr fun X => ?_) h2.symm
    by_cases hX : X ∈ A <;> simp [indicator, hX, total]
  filter_upwards [h1] with X hX h2
  simp only [h2] at hX
  by_cases h3 : Z X = 0
  · simp [h3] at hX
  · rw [ENNReal.mul_top h3] at hX; exact ENNReal.top_ne_one hX

end CriticalFK.P1758
