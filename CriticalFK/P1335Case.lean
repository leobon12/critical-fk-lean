import CriticalFK.P1335Size

/-! P1335: a relation in which a neutral mark has a nonzero coefficient holds on a null set only. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The levels of the rings are thin again and again. -/
def Thins (p : PrimaryData Ω) (ω : Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, Thin (ε * p.scale j) (p.finite j ω)

/-- The requests of the chunk coordinates. -/
structure Chunks (h : ℕ) (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) : Prop where
  inj : Function.Injective fun a => (n a).1
  get : ∀ a, (mosaicRequests h)[(n a).1]? = some (n a).2
  chunk : ∀ a, (n a).2.isChunk = true
  piece : ∀ (a : Fin (mosaicSchema (mosaicRequests h)).chunks) x P m, pieceWithChunk (finiteMosaicPieces x P h m) a = some (readMosaicPiece x P (mosaicRequests h) m (n a).1 (n a).2)

section
variable {h : ℕ} (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest)
  (γ : IntVec (mosaicSchema (mosaicRequests h)).chunks)

/-- The combination of the coordinates, in ring readings. -/
def comb (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℤ :=
  ∑ a, γ a * (reading x P m (n a).1 (n a).2 (cuts (n a).2).2 - reading x P m (n a).1 (n a).2 (cuts (n a).2).1)

/-- The coefficient of a mark; it depends on the code only. -/
def coef (k : ℕ) : ℤ := beta γ (fun a => (cuts (n a).2).1) (fun a => (cuts (n a).2).2) k

variable {n γ}

theorem comb_eq (hn : Chunks h n) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (H : finiteMosaicAdmissible x P h m) :
    ∑ a, γ a * (mosaicCoordinates x P h m).e a = comb n γ x P m :=
  Finset.sum_congr rfl fun a _ => by rw [coord_reading H a (hn.get a) (hn.chunk a) (hn.piece a x P m)]

theorem comb_measurable (P : ℝ) : Measurable fun z : PalmSample × MosaicMarks => comb n γ z.1 P z.2 := by
  unfold comb
  exact Finset.measurable_sum _ fun a _ => ((reading_measurable P _ _ _).sub (reading_measurable P _ _ _)).const_mul _

theorem coef_mark {k : ℕ} (hk : coef n γ k ≠ 0) : ∃ a t, (t = (cuts (n a).2).1 ∨ t = (cuts (n a).2).2) ∧ markOf t = some k := by
  by_contra hno
  push Not at hno
  refine hk ?_
  unfold coef beta
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [ite_eq_right (hno a _ (.inr rfl)), ite_eq_right (hno a _ (.inl rfl))]; ring

/-- The sample and the marks at which the relation holds in a legal chart. -/
def Holds (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) (γ : IntVec (mosaicSchema (mosaicRequests h)).chunks)
    (κ : ℤ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  finiteMosaicAdmissible x P h m ∧ comb n γ x P m + κ = 0

/-- **One coordinate.** -/
theorem mark_section (g : P1189.Tame p ω) (ht : Thins p ω) (hn : Chunks h n) {k : ℕ} (hk : coef n γ k ≠ 0) (κ : ℤ) (u : Seeds) (l : List ℕ) :
    volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ∀ᶠ j in atTop,
      Holds n γ κ (p.finite j ω) (p.scale j) (Function.update u (4, [], k) s, l)} = 0 := by
  rcases Set.eq_empty_or_nonempty {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ ∀ᶠ j in atTop,
      Holds n γ κ (p.finite j ω) (p.scale j) (Function.update u (4, [], k) s, l)} with h0 | ⟨s₀, -, hs₀⟩
  · rw [h0, measure_empty]
  obtain ⟨a₀, t₀, hat, htk⟩ := coef_mark hk
  obtain ⟨lo, hi, rfl, hmem⟩ := mem_times hat htk
  set r₀ := (n a₀).2 with hr₀
  set k₀ := l[(n a₀).1]?.getD 0 with hk₀
  have hslice : ∀ {j s}, Holds n γ κ (p.finite j ω) (p.scale j) (Function.update u (4, [], k) s, l) →
      Slice (p.finite j ω) (p.scale j) (mosaicRequests h) (Function.update u (4, [], k) s, l) (n a₀).1 r₀ := fun H =>
    slice_of (hn.chunk a₀) ((P865.fine_of H.1).valid _ _ (hn.get a₀))
  have hrings : ∀ᶠ j in atTop, Rings (p.finite j ω) (p.scale j) r₀ k₀ :=
    hs₀.mono fun j H => rings_of (hn.chunk a₀) ((P865.fine_of H.1).valid _ _ (hn.get a₀))
  obtain ⟨j₀, hj₀⟩ := hs₀.exists
  have hint : 0 ≤ (lo:ℝ) ∧ (lo:ℝ) < hi := by
    have h1 : MosaicTime.Interior (Function.update u (4, [], k) s₀, l) (.mark lo hi k) := by
      rcases hat with e | e <;> rw [e]
      · exact (hslice hj₀).plain.1.1
      · exact (hslice hj₀).plain.2.1
    exact ⟨h1.1, by exact_mod_cast h1.2.1⟩
  have hcut : (∀ t u, r₀ ≠ .central t u) → 0 < P1343.cut r₀ := by
    intro hne
    obtain ⟨j, hj⟩ := hrings.exists
    rcases hj with ⟨t, u, e⟩ | ⟨-, e, -, side, -, h1, -⟩
    · exact absurd e (hne t u)
    · exact h1
  obtain ⟨η, hη, hsize⟩ := size_ev g r₀ hcut
  let rest : ℕ → ℤ := fun j => ∑ a, γ a *
    ((if markOf (cuts (n a).2).2 = some k then 0 else reading (p.finite j ω) (p.scale j) (u, l) (n a).1 (n a).2 (cuts (n a).2).2) -
      (if markOf (cuts (n a).2).1 = some k then 0 else reading (p.finite j ω) (p.scale j) (u, l) (n a).1 (n a).2 (cuts (n a).2).1))
  refine measure_mono_null ?_ (level_null (n := fun j => ringSize (p.finite j ω) (p.scale j) r₀ k₀)
    (D := fun j => disc (p.finite j ω) (p.scale j) r₀ k₀) (c := fun j => (-κ - rest j) / coef n γ k) hint.1 hint.2 hη
    (g.scale.eventually_gt_atTop 0) ((hsize.and hrings).mono fun j hj => hj.1 _ hj.2)
    fun ε hε => ((ht ε hε).and_eventually hrings).mono fun j hj => hj.2.thin hj.1)
  rintro s ⟨hs, hev⟩
  refine ⟨hs, hev.mono fun j H => ?_⟩
  set m : MosaicMarks := (Function.update u (4, [], k) s, l) with hm
  have hsep : MarksSeparate (mosaicRequests h) m := H.1.1.2.2
  have ecut : cutAt (p.finite j ω) (p.scale j) m r₀ k₀ (.mark lo hi k) =
      ⌊(ringSize (p.finite j ω) (p.scale j) r₀ k₀ : ℝ) * ((lo:ℝ) + ((hi:ℝ) - lo) * s)⌋₊ := by
    simp [cutAt, mosaicTime, hm]
  have hle : cutAt (p.finite j ω) (p.scale j) m r₀ k₀ (.mark lo hi k) ≤ ringSize (p.finite j ω) (p.scale j) r₀ k₀ := by
    have S := hslice H
    rcases hat with e | e <;> rw [e]
    · exact S.lt.le.trans S.le
    · exact S.le
  have hread : ∀ a t, (t = (cuts (n a).2).1 ∨ t = (cuts (n a).2).2) → markOf t = some k →
      reading (p.finite j ω) (p.scale j) m (n a).1 (n a).2 t = reading (p.finite j ω) (p.scale j) m (n a₀).1 r₀ (.mark lo hi k) := by
    intro a t h1 h2
    obtain ⟨lo', hi', rfl, h3⟩ := mem_times h1 h2
    exact mark_reading hsep (hn.get a) (hn.get a₀) (hn.chunk a) (hn.chunk a₀) h3 hmem _ _
  have hsum := H.2
  unfold comb at hsum
  rw [sum_one (T := fun a => (cuts (n a).2).1) (U := fun a => (cuts (n a).2).2)
    (W := fun a t => reading (p.finite j ω) (p.scale j) m (n a).1 (n a).2 t) k _
    (fun a h1 => hread a _ (.inl rfl) h1) (fun a h1 => hread a _ (.inr rfl) h1)] at hsum
  have hrest : (∑ a, γ a * ((if markOf (cuts (n a).2).2 = some k then 0 else reading (p.finite j ω) (p.scale j) m (n a).1 (n a).2 (cuts (n a).2).2) -
      (if markOf (cuts (n a).2).1 = some k then 0 else reading (p.finite j ω) (p.scale j) m (n a).1 (n a).2 (cuts (n a).2).1))) = rest j := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    · split_ifs with h1
      · rfl
      · exact reading_unread _ _ _ _ _ _ _ _ _ h1
    · split_ifs with h1
      · rfl
      · exact reading_unread _ _ _ _ _ _ _ _ _ h1
  rw [hrest] at hsum
  rw [ecut] at hle
  refine ⟨hle, ?_⟩
  have e1 : reading (p.finite j ω) (p.scale j) m (n a₀).1 r₀ (.mark lo hi k) =
      disc (p.finite j ω) (p.scale j) r₀ k₀ ⌊(ringSize (p.finite j ω) (p.scale j) r₀ k₀ : ℝ) * ((lo:ℝ) + ((hi:ℝ) - lo) * s)⌋₊ := by
    rw [← ecut]; rfl
  rw [e1] at hsum
  refine Int.eq_ediv_of_mul_eq_right hk ?_
  change coef n γ k * _ + rest j + κ = 0 at hsum
  linarith

end

/-- **The mark case**: almost surely no relation in which a mark has a nonzero coefficient. -/
theorem mark_case (hp : ∀ j, Measurable (p.finite j)) [SFinite p.law] (hg : ∀ᵐ ω ∂p.law, P1189.Tame p ω) (ht : ∀ᵐ ω ∂p.law, Thins p ω)
    {h : ℕ} {n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest} (hn : Chunks h n)
    {γ : IntVec (mosaicSchema (mosaicRequests h)).chunks} {k : ℕ} (hk : coef n γ k ≠ 0) (κ : ℤ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), ¬ ∀ᶠ j in atTop, Holds n γ κ (p.finite j z.1) (p.scale j) z.2 := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hA : MeasurableSet {z : Ω × MosaicMarks | ∀ᶠ j in atTop, Holds n γ κ (p.finite j z.1) (p.scale j) z.2} := by
    simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have h1 : Measurable fun z : PalmSample × MosaicMarks => Holds n γ κ z.1 (p.scale j) z.2 :=
      (P1115.admissible_measurable (p.scale j) h).and
        (measurableSet_setOfPred.1 (((comb_measurable (n := n) (γ := γ) (p.scale j)).add_const κ) (measurableSet_singleton 0)))
    exact measurableSet_setOfPred.2 (P1681.along hp j (f := fun x m => Holds n γ κ x (p.scale j) m) h1)
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.measure_prod_null hA]
  filter_upwards [hg, ht] with ω g1 g2
  have hB := measurable_prodMk_left (x := ω) hA
  change mosaicMarkLaw _ = 0
  unfold mosaicMarkLaw
  rw [Measure.prod_apply_symm hB, lintegral_eq_zero_iff (measurable_measure_prodMk_right hB)]
  refine Eventually.of_forall fun l => ?_
  exact section_null (4, [], k) (measurable_prodMk_right hB) fun u => mark_section g1 g2 hn hk κ u l

end CriticalFK.P1335
