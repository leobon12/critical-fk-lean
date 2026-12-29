import CriticalFK.P1947Cell
import CriticalFK.P1854Plan

/-! P1947: `P1854.Gap8`: **the tree of the pair of fans shows the visits**, and its cells are the closed parts of the visits. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1947
open I01 S48 P1637 P1854

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → Seed}

section one
variable {q : Core Z} {E : EmbeddedPart} {S : Scene} (hq : ∀ b, SideOK Φ (q.2.2 b) (ζ (q.2.2 b))) (R : Reading Φ ζ q E S) (h0 : 0 < S.len)
include R

theorem gift_at (A : Adr) : giftAt S (tapesOf ζ q) A = gift (ζ (q.2.2 A.1)).1 (ζ (q.2.2 A.1)).2 A.2 := by
  unfold giftAt; rw [← R.germ A.1]; rfl
theorem smp_at (A : Adr) : smpAt S (tapesOf ζ q) A = smp (ζ (q.2.2 A.1)).1 (ζ (q.2.2 A.1)).2 A.2 := by
  unfold smpAt; rw [← R.germ A.1]; rfl
theorem born_at (A : Adr) : BornAt S (tapesOf ζ q) A ↔ P1854.Born (ζ (q.2.2 A.1)).1 (ζ (q.2.2 A.1)).2 A.2 := by
  unfold BornAt; rw [← R.germ A.1]; rfl

include hq
theorem len_at (A : Adr) : lenAt S (tapesOf ζ q) A = q.2.1 * Φ.size (q.2.2 A.1) A.2 := by
  unfold lenAt; rw [gift_at R, size_eq (hq A.1), R.len]

/-- The direction bit of the tree. -/
theorem up_at (b : Bool) (a : List ℕ) : P661.dirOf Φ q.1 (q.2.2 b) a = upAt S (tapesOf ζ q) (b,a) := by
  induction a using List.reverseRecOn with
  | nil => exact R.coin
  | append_singleton a i _ =>
    have hn : a ++ [i] ≠ [] := by simp
    unfold P661.dirOf upAt
    rw [ite_eq_right hn, right_eq (hq b)]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, smp_at R]
    rfl

/-- The chart of the cell on the sphere, in the frame of the marks. -/
theorem emb_at {e : Bool → S08.SphereClosureMap}
    (he : ∀ (b : Bool) (z : S07.ClosedDisk), S.side b z = K13.frame E.1.1.1 (S08.closureExtension (e b) (z : ℂ))) (A : Adr) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : emb S (tapesOf ζ q) A w = K13.frame E.1.1.1 (onto Φ (q.2.2 A.1) (e A.1) A.2 w) := by
  unfold emb onto
  have hm := view_maps (hq A.1) A.2 hw
  rw [gift_at R, ← view_eq (hq A.1), he, S11.closedRetraction_of_mem ⟨_, hm⟩]

theorem part_closure {e : Bool → S08.SphereClosureMap}
    (he : ∀ (b : Bool) (z : S07.ClosedDisk), S.side b z = K13.frame E.1.1.1 (S08.closureExtension (e b) (z : ℂ))) (a : S12.Address) :
    closure (emb S (tapesOf ζ q) (P661.sideOf a) '' Metric.ball 0 1) = K13.frame E.1.1.1 '' gluedCell Φ q.2 e a := by
  have h1 : emb S (tapesOf ζ q) (P661.sideOf a) '' Metric.ball 0 1 =
      K13.frame E.1.1.1 '' (onto Φ (q.2.2 (P661.sideOf a).1) (e (P661.sideOf a).1) (P661.sideOf a).2 '' Metric.ball 0 1) := by
    rw [image_image]
    exact image_congr fun w hw => emb_at hq R he _ (Metric.ball_subset_closedBall hw)
  rw [h1, ← (K13.frame E.1.1.1).image_closure, closure_image (onto_continuous (hq _).good _ _), cell_onto]

include h0
/-- **One address: the node shows the visit.** -/
theorem shows_at {D : K13.Data} {a : S12.Address} {V : K13.Visit} (s : State S (tapesOf ζ q) D (P661.sideOf a) V) :
    V.Shows D.1 a (P661.treeLim Φ q a) := by
  obtain ⟨A, hA⟩ : ∃ A, A = P661.sideOf a := ⟨_, rfl⟩
  have hz := hq A.1
  rw [← hA] at s
  set z := q.2.2 A.1 with hzd
  set L := q.2.1 * Φ.size z A.2 with hLd
  have hL : lenAt S (tapesOf ζ q) A = L := len_at hq R A
  have hL0 : 0 < L := by
    have : 0 < Φ.size z A.2 := P660.size_pos hz.good _ _
    rw [hLd, R.len]; exact mul_pos h0 this
  have hf := s.follows
  rw [hL, smp_at R] at hf
  have hpath : S07.branchPath (P650.br (smp (ζ z).1 (ζ z).2 A.2)) = Φ.path z A.2 := (path_eq hz A.2).symm
  have hreg : S07.CornerRegular (Φ.path z A.2) := (hz.good A.2).1.2.2.1.1
  have hsides : ∀ c u, V.len D.1 c (V.start + Real.toNNReal L * u) = L * S07.sidePath (Φ.path z A.2) c u := fun c u => by
    rw [← hpath]; exact hf.sides c u
  have hper : V.len D.1 .left V.start + V.len D.1 .right V.start = L := by
    have h1 := hsides .left 0
    have h2 := hsides .right 0
    rw [mul_zero, add_zero] at h1 h2
    have h3 : S07.sidePath (Φ.path z A.2) .left 0 + S07.sidePath (Φ.path z A.2) .right 0 = 1 := (hz.good A.2).1.2.2.2.2.2.2.2.1
    rw [h1, h2, ← mul_add, h3, mul_one]
  have hsrc : V.sourceNumber D.1 = if P1854.Born (ζ z).1 (ζ z).2 A.2 then (ζ z).2.1 A.2 0 else 0 := by
    rw [s.source]
    by_cases hb : BornAt S (tapesOf ζ q) A
    · rw [ite_eq_left hb, ite_eq_left ((born_at R A).1 hb)]; rfl
    · rw [ite_eq_right hb, ite_eq_right fun k => hb ((born_at R A).2 k)]
  have hslot : ∀ i, V.label D.1 i = (P661.slotOf Φ z A.2 i).getD 1 := fun i => by
    unfold K13.Visit.label
    rw [s.spot, slot_eq hz, gift_at R, hL, hsrc, hper]
    show (match if (gift (ζ z).1 (ζ z).2 A.2).Left (ζ z).2.1 i then some (L * (gift (ζ z).1 (ζ z).2 A.2).place (ζ z).2.1 i) else none with
      | none => (1 : ℝ) | some y => _) = _
    by_cases hl : (gift (ζ z).1 (ζ z).2 A.2).Left (ζ z).2.1 i
    · rw [ite_eq_left hl, ite_eq_left hl]
      show Int.fract (_ + L * _ / L) = Int.fract _
      rw [mul_div_cancel_left₀ _ hL0.ne']
    · rw [ite_eq_right hl, ite_eq_right hl]; rfl
  have hlt : ∀ i x, P661.slotOf Φ z A.2 i = some x → x < 1 := fun i x hx => by
    rw [slot_eq hz] at hx
    split_ifs at hx <;> (rw [← Option.some.inj hx]; exact Int.fract_lt_one _)
  have key : V.Shows D.1 a (P661.nodeLim Φ (Encodable.encode a) q.2.1 (P661.dirOf Φ q.1 z A.2) z A.2) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, fun t => ?_, fun i => ?_, fun i => ?_⟩
    · refine Prod.ext ?_ ?_
      · show Φ.positive z A.2 = V.positive
        rw [s.positive, gift_at R, positive_eq hz]
      · show P661.dirOf Φ q.1 z A.2 = V.up
        rw [s.up]; exact up_at hq R A.1 A.2
    · show (if Φ.Fresh z A.2 then Φ.marks z A.2 0 else 0) = _
      rw [hsrc, hz.marks]
      by_cases hb : Φ.Fresh z A.2
      · rw [ite_eq_left hb, ite_eq_left ((fresh_iff hz _).1 hb)]
      · rw [ite_eq_right hb, ite_eq_right fun k => hb ((fresh_iff hz _).2 k)]
    · show ENNReal.ofReal (L * (Φ.path z A.2).1.toReal) = (S07.branchPath (V.branch D.1)).1 - V.start
      rw [hf.life, hpath, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top, ENNReal.ofReal_mul hL0.le, ENNReal.ofReal_toReal hreg.2.1.ne]
    · show ENNReal.ofReal (L ^ 2 * (T.disk (Φ.node z A.2)).totalArea) = _
      have h1 : (T.disk (Φ.node z A.2)).area univ = ((gift (ζ z).1 (ζ z).2 A.2).disk.1.2.1 : Measure ℂ) (Metric.ball 0 1) := by
        rw [← disk_area hz, ← measure_add_measure_compl (μ := (T.disk (Φ.node z A.2)).area) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet,
          show (T.disk (Φ.node z A.2)).area (Metric.ball 0 1)ᶜ = 0 from (hz.good A.2).1.1.2.2.1, add_zero]
      rw [s.area, hL, gift_at R]
      unfold LoopDisk.totalArea
      rw [h1, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have h1 : V.start + Real.toNNReal L * (Real.toNNReal L⁻¹ * t) = V.start + t := by
        rw [← mul_assoc, ← Real.toNNReal_mul hL0.le, mul_inv_cancel₀ hL0.ne', Real.toNNReal_one, one_mul]
      have h2 := hsides .left (Real.toNNReal L⁻¹ * t)
      have h3 := hsides .right (Real.toNNReal L⁻¹ * t)
      rw [h1] at h2 h3
      exact ⟨h2.symm, h3.symm⟩
    · show (Sum.inr ((P661.slotOf Φ z A.2 i).getD 1) : Unit ⊕ ℝ) = _
      rw [hslot]
    · show (Sum.inr (P661.orderOf (P661.slotOf Φ z A.2 i.unpair.1) (P661.slotOf Φ z A.2 i.unpair.2)) : Unit ⊕ ℕ) = _
      rw [hslot, hslot, order_label (hlt _) (hlt _)]
  rw [hzd, hA] at key
  exact key

end one

/-- **`P1854.Gap8`.** -/
theorem Gap8_of : CriticalFK.P1854.Gap8 := by
  intro Ω Z _ _ _ _ T Φ ζ K w hK Y _ _ μ q E S r
  have hm := hK.markov
  have hp : IsProbabilityMeasure Φ.law := w.fan.2.2.2.1
  have hside : ∀ᵐ y ∂μ, ∀ b, SideOK Φ ((q y).2.2 b) (ζ ((q y).2.2 b)) := by
    have h1 := fans_both w.fan (sideOK_ae w)
    have s1 := P1699.fairBit_prob
    have s2 := P1361.mixedLength_prob
    have s3 : SFinite (coreLaw Φ) := by unfold coreLaw pairFanLaw; infer_instance
    have h2 : μ.map q = coreLaw Φ := by
      have h3 := congrArg (Measure.map Prod.fst) r.law
      rw [Measure.map_map measurable_fst (r.core.prodMk r.part)] at h3
      exact h3.trans (Measure.fst_compProd _ _)
    rw [← h2] at h1
    exact ae_of_ae_map r.core.aemeasurable h1
  filter_upwards [hside, r.reads, ae_of_ae_map r.scene.aemeasurable r.isScene.shape] with y hq R hS D V _ _ hV
  obtain ⟨e, -, hfit, he⟩ := R.glued
  intro v a
  have s := hV (P661.sideOf a)
  rw [P661.sideAddress_sideOf] at s
  have hpart : closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) = K13.frame (E y).1.1.1 '' gluedCell Φ (q y).2 e a := by
    rw [s.part]; exact part_closure hq R he a
  refine ⟨⟨_, rfl, shows_at hq R hS.len s⟩, ?_, ?_⟩
  · rw [hpart]; exact core_eq (fun b => (hq b).good) (fun b => (hq b).onto) (fun _ => rfl) hfit.cells a
  · rw [hpart]; exact congrArg _ (placed_eq (fun b => (hq b).good) hfit.cells a)

end CriticalFK.P1947
#print axioms CriticalFK.P1947.Gap8_of
