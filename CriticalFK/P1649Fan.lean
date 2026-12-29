import CriticalFK.P964Law

/-! P1649: at a fresh node of the limit the first label is inside of the rim, not at its root. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open S48 I01 S03 P659 P1160 P1374 P964

/-- If the source is fresh then the first label is an inner point of the rim. -/
def Far (τ : Tail) : Prop := τ.1 ≠ 0 → ∃ r ∈ Ioo (0 : ℝ) 1, τ.2.2.1 0 = .inr r

theorem far_measurable : MeasurableSet {τ | Far τ} := by
  have ml : Measurable fun τ : Tail => τ.2.2.1 0 := (measurable_pi_apply 0).comp measurable_snd.snd.fst
  have e : {τ | Far τ} = {τ : Tail | τ.1 = 0} ∪ (fun τ : Tail => τ.2.2.1 0) ⁻¹' (Sum.inr '' Ioo (0 : ℝ) 1) := by
    ext τ
    simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_image, Far]
    constructor
    · intro h
      by_cases h0 : τ.1 = 0
      · exact .inl h0
      · obtain ⟨r, h1, h2⟩ := h h0; exact .inr ⟨r, h1, h2.symm⟩
    · rintro (h | ⟨r, h1, h2⟩) h0
      · exact absurd h h0
      · exact ⟨r, h1, h2.symm⟩
  rw [e]
  exact (measurableSet_eq_fun measurable_fst measurable_const).union (ml (measurableSet_inr_image.2 measurableSet_Ioo))

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- The source number and the first entry do not add up to one turn. -/
def Apart (Φ : FanSpace T Z) (z : Z) : Prop := P661.Nice Φ z ∧ ∀ a, Φ.marks z a 1 + Φ.marks z a 0 ≠ 1

theorem apart_ae (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Apart Φ z := by
  refine (P661.nice_ae h).and ?_
  refine ae_all_iff.2 fun b => ?_
  have hS : MeasurableSet {m : List ℕ → ℕ → ℝ | m b 1 + m b 0 = 1} :=
    measurableSet_eq_fun ((P661.entry_measurable b 1).add (P661.entry_measurable b 0)) measurable_const
  refine (P661.ae_marks h hS (P660.marks_null (b, 0) hS fun m => ?_)).mono fun z hz => hz
  refine measure_mono_null (t := {1 - m b 1}) (fun x hx => ?_) (P661.seed_singleton _)
  have h3 : P660.put m (b, 0) x b 1 + P660.put m (b, 0) x b 0 = 1 := hx
  rw [show P660.put m (b, 0) x b 0 = x from P660.put_same m (b, 0) x,
    P660.put_ne m x (e := (b, 0)) (fun e => one_ne_zero (Prod.ext_iff.1 e).2)] at h3
  exact eq_sub_of_add_eq' h3

theorem fan_far (h0 : Φ.start = none) (hG : P661.GoodSide Φ z) (hg : ∀ a, P660.GoodStep T (Φ.node z a)) (hn : Apart Φ z) (n : ℕ) (r : ℝ) (d : Bool) (a : List ℕ) :
    Far (tl (Φ.marks z a 0) (P661.nodeLim Φ n r d z a)) := by
  intro h
  have hf : Φ.Fresh z a := by
    by_contra hf; exact h (ite_eq_right hf)
  have he : P661.entryAt Φ z a 0 = Φ.marks z a 1 := by unfold P661.entryAt; rw [hf.1]
  refine ⟨Int.fract (P661.entryAt Φ z a 0 + Φ.marks z a 0), ⟨(Int.fract_nonneg _).lt_of_ne fun h1 => ?_, Int.fract_lt_one _⟩, ?_⟩
  · have h1 := h1.symm
    rw [Int.fract_eq_iff, he] at h1
    obtain ⟨-, -, k, hk⟩ := h1
    rw [sub_zero] at hk
    have h2 := hG.marks.1 a 0
    have h3 := hG.marks.1 a 1
    have h4 : (0 : ℝ) < k := by rw [← hk]; exact add_pos h3.1 h2.1
    have h5 : (k : ℝ) < 2 := by rw [← hk]; linarith [h3.2, h2.2]
    have h6 : 0 < k := by exact_mod_cast h4
    have h7 : k < 2 := by exact_mod_cast h5
    obtain rfl : k = 1 := by omega
    exact hn.2 a (by exact_mod_cast hk)
  · change (.inr ((P661.slotOf Φ z a 0).getD 1) : Unit ⊕ ℝ) = _
    unfold P661.slotOf P661.placeAt
    rw [ite_eq_left ?_, ite_eq_left hf]
    · rfl
    · rcases (rim_state h0 hg hn.1 a).2 with h1 | h1
      · rw [he, h1]; exact hG.marks.1 _ _
      · exact absurd hf.1 h1.1
end fan

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Free pairs along a subsequence of given scales. -/
theorem free_far (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      ∀ᵐ y ∂p.law, Conv p y ∧ ∀ A, Far (limT (p.limit y) A) := by
  replace h3 := P660.Placement_of h3
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ := h3 Ω Z T Φ h h0 P hP hPl
  let R : P661.Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have nice : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, Apart Φ (q.2 s) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (apart_ae h))
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 ∧ ∀ s, Apart Φ ((R.q y).2.2 s) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 ∧ ∀ s, Apart Φ (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae ((P1376.typical_ae h).and nice)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hpl : ∀ᵐ y ∂law, 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := by
    filter_upwards [a6] with y ⟨b1, _, b2, b3⟩
    exact ⟨b1, b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [hpl, typ] with y b h2 using P661.conv_of h0 hsl b.2 b.1 fun s => (h2.1.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hw : ∀ᵐ y ∂law, ∀ j, palmWeight (R.scale j) (R.x j y) ≠ 0 := ae_all_iff.2 fun j => by
    have := free_weight (R.scale j)
    rw [← show law.map (x j) = pairLaw (R.scale j) from (a2 j).2] at this
    exact ae_of_ae_map (a2 j).1.aemeasurable this
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, ?_⟩
  filter_upwards [hc, P661.tree_version hN, typ, hpl, hw] with y h1 h2 h3 ⟨b1, b2⟩ h4
  have ga : P661.GoodAt Φ R y := ⟨h2, fun s => (h3.1.pair s).1, b1⟩
  have e1 : ∀ A, ((R.data Φ).limit y).tree A = R.node Φ A y := h2
  refine ⟨⟨h4, fun A => (P661.labels_of h0 b2 ga h1 A).1, fun A => (P661.labels_of h0 b2 ga h1 A).2.2.2, fun A => ?_⟩, fun A => ?_⟩
  · have e0 : ((R.data Φ).limit y).perimeter [] = (R.q y).2.1 := by
      rw [perimeter_start]
      change P1311.start (R.tree Φ y []) = _
      rw [h2]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start]
      change (R.q y).2.1 * Φ.size ((R.q y).2.2 false) [] * S07.perimeter (Φ.path ((R.q y).2.2 false) []) 0 = _
      rw [(h3.1.pair false).1.one]
      change (R.q y).2.1 * 1 * 1 = _
      ring
    unfold val
    rw [e0, e1]
    exact fan_good h3.1 b1 _ _ _ _
  · unfold limT
    rw [e1, show ((R.data Φ).limit y).sources (Encodable.encode A) = _ from R.sources_encode Φ y A]
    exact fan_far h0 (h3.1.pair _).1 (h3.1.pair _).2.1 (h3.2 _) _ _ _ _

/-- **Every node of the limit has the labels of a fan.** -/
theorem far_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (X : Ext p) : ∀ᵐ ω ∂p.law, ∀ A, Far (limT (p.limit ω) A) := by
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, yg⟩ := free_far h1 h3 p.scale X.pos X.scale
  have pp := X.prob
  obtain ⟨b1, b2⟩ := borel_tail
  have hyP : Tendsto y.scale atTop atTop := by rw [ys]; exact X.scale.comp ht.tendsto_atTop
  have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable X.tree [])
  have key : ∀ (A : S12.Address) (m : ℕ), ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      limT (p.limit ω) A ∈ {e | Far e} := by
    intro A m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := X.bound _ hm
    obtain ⟨s, a, rfl⟩ : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
    have mo := P964.obs_measurable P660.ring_law s a
    have c1 : ∀ᵐ ω ∂p.law, Tendsto (fun j => P964.obs P660.ring_law s a (p.finite (t j) ω)) atTop (𝓝 (limT (p.limit ω) (sideAddress s a))) :=
      X.conv.mono fun ω h => (h.obs X.scale s a).comp ht.tendsto_atTop
    have c2 : ∀ᵐ ω ∂y.law, Tendsto (fun j => P964.obs P660.ring_law s a (y.finite j ω)) atTop (𝓝 (limT (y.limit ω) (sideAddress s a))) :=
      yg.mono fun ω h => h.1.obs hyP s a
    refine limit_null (μ := p.law) (ν := y.law) (K := K) (f := fun j ω => P964.obs P660.ring_law s a (p.finite (t j) ω))
      (g := fun j ω => P964.obs P660.ring_law s a (y.finite j ω))
      (u := fun ω => limT (p.limit ω) (sideAddress s a)) (v := fun ω => limT (y.limit ω) (sideAddress s a))
      (Wj := fun j => {ω | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode (p.finite (t j) ω))})
      (fun j => mo.comp (X.finite _)) (fun j => mo.comp (yf _).1)
      (aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mo.comp (X.finite (t j))).aemeasurable) c1)
      (aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mo.comp (yf j).1).aemeasurable) c2)
      (fun j => (readCode_measurable.comp (X.finite _)) (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c})))
      hK c1 c2 ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_ far_measurable.nullMeasurableSet
      (yg.mono fun ω h => h.2 _)
    · filter_upwards [X.conv] with ω q q4
      have q5 := ((read_tendsto X.scale q.weight q.node (q.good []).root s a).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [ht.tendsto_atTop.eventually hbound] with j hj V hV
      have hj' := hj s a V hV
      have m1 : MeasurableSet {x | P964.obs P660.ring_law s a x ∈ V} := mo hV
      have m2 : MeasurableSet {x | Window ((m : ℝ) + 2) (p.scale (t j)) s (readCode x) ∧ P964.obs P660.ring_law s a x ∈ V} :=
        (readCode_measurable (MeasurableSet.of_discrete (s := {c | Window ((m : ℝ) + 2) (p.scale (t j)) s c}))).inter m1
      have l2 := (yf j).2
      rw [show y.scale j = p.scale (t j) by rw [ys]; rfl] at l2
      rw [← l2, Measure.map_apply (X.finite _) m2, Measure.map_apply (yf j).1 m1] at hj'
      exact hj'
  filter_upwards [ae_all_iff.2 fun A => ae_all_iff.2 fun m => key A m, X.conv] with ω h hc A
  have h4 := (hc.good []).root
  change 0 < (p.limit ω).perimeter [] at h4
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹)
  refine h A m ⟨?_, ?_⟩
  · refine inv_lt_of_inv_lt₀ h4 ?_
    linarith [le_max_right ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]
  · linarith [le_max_left ((p.limit ω).perimeter []) ((p.limit ω).perimeter [])⁻¹]

end CriticalFK.P1649
