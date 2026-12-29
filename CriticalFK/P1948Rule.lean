import CriticalFK.P1948Boxes

/-! P1948: a rule which reads certificates from 0/1 coordinates of the payload. `base m k` is an event of the reading κ(r); for each n the
coordinate `bit m n` is 0 or 1 at finite size, and if it is 1 then κ must lie in `ok m n`. From three facts at almost every sample (`below`,
`above`, `finer`) the supremum of the values over all certified codes is the regularized number Y. No geometry. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1948
open P595

/-- What a rule consists of: events of the content, and places of the 0/1 coordinates. -/
structure Rule (K : Type) [MeasurableSpace K] where
  base : ℕ → ℕ → Set K
  bit : ℕ → ℕ → ℕ
  ok : ℕ → ℕ → Set K
  base_meas : ∀ m k, MeasurableSet (base m k)
  ok_meas : ∀ m n, MeasurableSet (ok m n)

namespace Rule
variable {K : Type} [MeasurableSpace K] (T : Rule K)

/-- The first N bits certify. -/
def Cert (N m : ℕ) (c : K) (v : ℕ → ℝ≥0∞) : Prop := ∀ n < N, v (T.bit m n) < 2 / 3 ∨ c ∈ T.ok m n

/-- Code m is certified for buffer k. -/
def Vis (m k : ℕ) : Set (K × (ℕ → ℝ≥0∞)) := {p | p.1 ∈ T.base m k ∧ ∀ n, p.2 (T.bit m n) < 2 / 3 ∨ p.1 ∈ T.ok m n}

theorem vis_measurable (m k : ℕ) : MeasurableSet (T.Vis m k) := by
  refine (measurable_fst (T.base_meas m k)).inter ?_
  have : {p : K × (ℕ → ℝ≥0∞) | ∀ n, p.2 (T.bit m n) < 2 / 3 ∨ p.1 ∈ T.ok m n} =
      ⋂ n, ({p | p.2 (T.bit m n) < 2 / 3} ∪ {p | p.1 ∈ T.ok m n}) := by ext p; simp
  change MeasurableSet {p : K × (ℕ → ℝ≥0∞) | ∀ n, p.2 (T.bit m n) < 2 / 3 ∨ p.1 ∈ T.ok m n}
  rw [this]
  exact .iInter fun n => (((measurable_pi_apply (T.bit m n)).comp measurable_snd) measurableSet_Iio).union
    (measurable_fst (T.ok_meas m n))

/-- The supremum of the values of all certified codes. -/
def value (val : ℕ → ℕ) (p : K × (ℕ → ℝ≥0∞)) : ℝ≥0∞ := ⨆ (k) (m) (_ : p ∈ T.Vis m k), p.2 (val m)

theorem value_measurable (val : ℕ → ℕ) : Measurable (T.value val) := by
  refine .iSup fun k => .iSup fun m => ?_
  have h2 : Measurable fun p : K × (ℕ → ℝ≥0∞) => p.2 (val m) := (measurable_pi_apply _).comp measurable_snd
  have h3 : (fun p : K × (ℕ → ℝ≥0∞) => ⨆ (_ : p ∈ T.Vis m k), p.2 (val m)) = (T.Vis m k).indicator fun p => p.2 (val m) := by
    funext p
    by_cases hv : p ∈ T.Vis m k <;> simp [hv]
  rw [h3]
  exact h2.indicator (T.vis_measurable m k)
end Rule

variable {Z R X : Type} [MeasurableSpace Z] [MeasurableSpace R] [TopologicalSpace X] [MeasurableSpace X]
  {ν : Measure Z} {E : ℕ → Set Z} {S : Set Z} {r : Z → R} {G : ℕ → Z → X} {F : Z → X}
  [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

omit [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] in
/-- Finite events which a sample outside of Q meets only finitely often have at last at most the mass of Q. -/
theorem small_of_limsup (h : Stable ν E S r G F) {C : ℕ → Set Z} (hC : ∀ j, NullMeasurableSet (C j) ν) {Q : Set Z}
    (hQ : ∀ z ∉ Q, ∀ᶠ j in atTop, z ∉ C j) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ j in atTop, ν.restrict (E j) (C j) ≤ ν.restrict S Q + ε := by
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  have hev := h.vanish (C := fun j => C j \ toMeasurable (ν.restrict S) Q)
    (fun j => (hC j).diff (measurableSet_toMeasurable _ _).nullMeasurableSet)
    (.of_forall fun z => by
      by_cases hzQ : z ∈ Q
      · exact .of_forall fun j hj => hj.2 (subset_toMeasurable _ _ hzQ)
      · exact (hQ z hzQ).mono fun j hj hj' => hj hj'.1) h2
  filter_upwards [hev, h.outside.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h2))] with j a b
  refine (measure_mono (?_ : _ ⊆ (C j \ toMeasurable (ν.restrict S) Q) ∪ toMeasurable (ν.restrict S) Q)).trans
    ((measure_union_le _ _).trans ?_)
  · intro z hz
    by_cases h6 : z ∈ toMeasurable (ν.restrict S) Q
    · exact Or.inr h6
    · exact Or.inl ⟨hz, h6⟩
  · have h6 := h.stage_le j (toMeasurable (ν.restrict S) Q)
    rw [measure_toMeasurable] at h6
    calc _ ≤ ε / 2 + (ν.restrict S Q + ε / 2) := add_le_add a (h6.trans (add_le_add le_rfl b))
      _ = ν.restrict S Q + ε := by rw [add_left_comm, ENNReal.add_halves]

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- A certificate which holds at almost every sample from some size on, for enough bits, is secure. -/
theorem secure_rule (h : Stable ν E S r G F) {K : Type} [MeasurableSpace K] (T : Rule K) {κ : R → K} (hκ : Measurable κ)
    {f : X → ℕ → ℝ≥0∞} (hf : ∀ n, Continuous fun x => f x n) {D : Set R} (hD : MeasurableSet D) (m k : ℕ) {Bad : ℕ → Set Z}
    (hB : ∀ j, NullMeasurableSet (Bad j) ν)
    (hz : ∀ᵐ z ∂ν.restrict S, r z ∈ D → κ (r z) ∈ T.base m k →
      ∃ N, ∀ᶠ j in atTop, T.Cert N m (κ (r z)) (f (G j z)) → z ∉ Bad j) :
    SecureL ν E S r G F {z | r z ∈ D ∧ (κ (r z),f (F z)) ∈ T.Vis m k} Bad := by
  intro ε hε
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  have h4 : ε / 2 / 2 ≠ 0 := (ENNReal.half_pos h2).ne'
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 h.fin
  let C : ℕ → ℕ → Set Z := fun N j => {z | r z ∈ D ∧ κ (r z) ∈ T.base m k ∧ T.Cert N m (κ (r z)) (f (G j z))} ∩ Bad j
  have hCm (N j : ℕ) : NullMeasurableSet (C N j) ν := by
    refine NullMeasurableSet.inter ?_ (hB j)
    have e : {z | r z ∈ D ∧ κ (r z) ∈ T.base m k ∧ T.Cert N m (κ (r z)) (f (G j z))} =
        r ⁻¹' (D ∩ κ ⁻¹' T.base m k) ∩ ⋂ n, ⋂ (_ : n < N), ({z | f (G j z) (T.bit m n) < 2 / 3} ∪ r ⁻¹' (κ ⁻¹' T.ok m n)) := by
      ext z; simp [Rule.Cert, and_assoc]
    rw [e]
    refine (h.read.nullMeasurableSet_preimage (hD.inter (hκ (T.base_meas m k)))).inter (.iInter fun n => .iInter fun _ => ?_)
    exact ((((hf _).measurable.comp (h.stage j)) measurableSet_Iio).nullMeasurableSet).union
      (h.read.nullMeasurableSet_preimage (hκ (T.ok_meas m n)))
  let Q : ℕ → Set Z := fun N => ⋂ J : ℕ, ⋃ j : ℕ, ⋃ (_ : J ≤ j), C N j
  have hQm (N : ℕ) : NullMeasurableSet (Q N) (ν.restrict S) :=
    (NullMeasurableSet.iInter fun J => .iUnion fun j => .iUnion fun _ => hCm N j).mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hQa : Antitone Q := by
    intro N N' hN z hz
    refine mem_iInter.2 fun J => ?_
    obtain ⟨j, hj, h1, h3⟩ := mem_iUnion₂.1 (mem_iInter.1 hz J)
    exact mem_iUnion₂.2 ⟨j, hj, ⟨h1.1, h1.2.1, fun n hn => h1.2.2 n (hn.trans_le hN)⟩, h3⟩
  have hQ0 : ν.restrict S (⋂ N, Q N) = 0 := by
    refine measure_mono_null ?_ hz
    intro z hz hc
    have h0 := mem_iInter.1 hz 0
    obtain ⟨j, -, h1, -⟩ := mem_iUnion₂.1 (mem_iInter.1 h0 0)
    obtain ⟨N, hN⟩ := hc h1.1 h1.2.1
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hN
    obtain ⟨j, hj, h3, h5⟩ := mem_iUnion₂.1 (mem_iInter.1 (mem_iInter.1 hz N) J)
    exact hJ j hj h3.2.2 h5
  obtain ⟨N, hN⟩ : ∃ N, ν.restrict S (Q N) ≤ ε / 2 / 2 := by
    have h1 := tendsto_measure_iInter_atTop (μ := ν.restrict S) hQm hQa ⟨0, measure_ne_top _ _⟩
    rw [hQ0] at h1
    exact (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h4))).exists
  have h5 : ∀ᶠ j in atTop, ν.restrict (E j) (C N j) ≤ ε := by
    filter_upwards [small_of_limsup h (hCm N) (Q := Q N) (fun z hz => by
      simp only [Q, mem_iInter, not_forall, mem_iUnion, not_exists] at hz
      obtain ⟨J, hJ⟩ := hz
      exact (eventually_ge_atTop J).mono fun j hj hj' => hJ j hj hj') h2] with j hj
    exact hj.trans ((add_le_add (hN.trans ENNReal.half_le_self) le_rfl).trans_eq (ENNReal.add_halves ε))
  -- one rectangle for each pattern of the first N bits
  let box : Finset ℕ → Set R × Set X := fun σ =>
    (D ∩ κ ⁻¹' T.base m k ∩ ⋂ n ∈ σ, κ ⁻¹' T.ok m n, ⋂ n ∈ Finset.range N \ σ, {x | f x (T.bit m n) < 2 / 3})
  let l : List (Set R × Set X) := (Finset.range N).powerset.toList.map box
  have hl (φ : Z → X) : hits l r φ = {z | r z ∈ D ∧ κ (r z) ∈ T.base m k ∧ T.Cert N m (κ (r z)) (f (φ z))} := by
    ext z
    constructor
    · rintro ⟨p, hp, h1, h3⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hp
      refine ⟨h1.1.1, h1.1.2, fun n hn => ?_⟩
      by_cases hs : n ∈ σ
      · exact Or.inr (mem_iInter₂.1 h1.2 n hs)
      · exact Or.inl (mem_iInter₂.1 h3 n (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hn, hs⟩))
    · rintro ⟨h1, h3, h6⟩
      let σ := (Finset.range N).filter fun n => κ (r z) ∈ T.ok m n
      refine ⟨box σ, List.mem_map.2 ⟨σ, Finset.mem_toList.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩,
        ⟨⟨h1, h3⟩, mem_iInter₂.2 fun n hn => (Finset.mem_filter.1 hn).2⟩, mem_iInter₂.2 fun n hn => ?_⟩
      obtain ⟨h7, h8⟩ := Finset.mem_sdiff.1 hn
      exact (h6 n (Finset.mem_range.1 h7)).resolve_right fun h9 => h8 (Finset.mem_filter.2 ⟨h7, h9⟩)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨(hD.inter (hκ (T.base_meas m k))).inter (.biInter (Finset.countable_toSet σ) fun n _ => hκ (T.ok_meas m n)),
      isOpen_biInter_finset fun n _ => isOpen_Iio.preimage (hf _)⟩
  · rw [hl, show {z | r z ∈ D ∧ (κ (r z),f (F z)) ∈ T.Vis m k} \
      {z | r z ∈ D ∧ κ (r z) ∈ T.base m k ∧ T.Cert N m (κ (r z)) (f (F z))} = ∅ from
        sdiff_eq_empty.2 fun z hz => ⟨hz.1, hz.2.1, fun n _ => hz.2.2 n⟩, measure_empty]
    exact bot_le
  · filter_upwards [h5] with j hj
    rwa [hl]

omit [TopologicalSpace.PseudoMetrizableSpace X] in
theorem hits_null {l : List (Set R × Set X)} (hl : Boxes l) (hr : AEMeasurable r ν) {φ : Z → X} (hφ : Measurable φ) :
    NullMeasurableSet (hits l r φ) ν := by
  have e : hits l r φ = ⋃ p ∈ {p | p ∈ l}, r ⁻¹' p.1 ∩ φ ⁻¹' p.2 := by
    ext z; simp only [hits, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_preimage, exists_prop]
  rw [e]
  exact .biUnion (List.finite_toSet l).countable fun p hp =>
    (hr.nullMeasurableSet_preimage (hl p hp).1).inter (hφ (hl p hp).2.measurableSet).nullMeasurableSet

/-- For one buffer k: if at almost every sample in D some code is certified at all large sizes, bit by bit, then some code is
certified in the limit payload. Nothing is asked about the other codes: their bits need not settle. -/
theorem fine_rule (h : Stable ν E S r G F) {K : Type} [MeasurableSpace K] (T : Rule K) {κ : R → K} (hκ : Measurable κ)
    {f : X → ℕ → ℝ≥0∞} (hf : ∀ n, Continuous fun x => f x n) {D : Set R} (hD : MeasurableSet D) (k : ℕ)
    (hz : ∀ᵐ z ∂ν.restrict S, r z ∈ D → ∃ m, κ (r z) ∈ T.base m k ∧
      ∀ n, ∀ᶠ j in atTop, f (G j z) (T.bit m n) ≤ 1 / 2 ∨ κ (r z) ∈ T.ok m n) :
    ∀ᵐ z ∂ν.restrict S, r z ∈ D → ∃ m, (κ (r z),f (F z)) ∈ T.Vis m k := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 h.fin
  have hac : ν.restrict S ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  have hhalf : (1:ℝ≥0∞) / 2 < 2 / 3 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]; norm_num
  rw [ae_iff]
  refine null_of_le 3 fun ε hε _ => ?_
  -- finitely many codes suffice up to ε
  let Q : ℕ → Set Z := fun M => {z | r z ∈ D ∧ ∀ m < M, κ (r z) ∈ T.base m k →
    ∃ n, ∃ᶠ j in atTop, 1 / 2 < f (G j z) (T.bit m n) ∧ κ (r z) ∉ T.ok m n}
  have hb (j m n : ℕ) : NullMeasurableSet {z | 1 / 2 < f (G j z) (T.bit m n)} ν :=
    (((hf _).measurable.comp (h.stage j)) measurableSet_Ioi).nullMeasurableSet
  have hQm (M : ℕ) : NullMeasurableSet (Q M) (ν.restrict S) := by
    have e : Q M = r ⁻¹' D ∩ ⋂ m, ⋂ (_ : m < M), ((r ⁻¹' (κ ⁻¹' T.base m k))ᶜ ∪
        ⋃ n, ⋂ J : ℕ, ⋃ j, ⋃ (_ : J ≤ j), {z | 1 / 2 < f (G j z) (T.bit m n)} ∩ (r ⁻¹' (κ ⁻¹' T.ok m n))ᶜ) := by
      ext z
      simp only [Q, frequently_atTop, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union, mem_compl_iff, mem_iUnion,
        exists_prop, imp_iff_not_or]
    rw [e]
    refine NullMeasurableSet.mono_ac ?_ hac
    exact (h.read.nullMeasurableSet_preimage hD).inter (.iInter fun m => .iInter fun _ =>
      (h.read.nullMeasurableSet_preimage (hκ (T.base_meas m k))).compl.union (.iUnion fun n => .iInter fun J => .iUnion fun j =>
        .iUnion fun _ => (hb j m n).inter (h.read.nullMeasurableSet_preimage (hκ (T.ok_meas m n))).compl))
  have hQa : Antitone Q := fun M M' hM z hz => ⟨hz.1, fun m hm => hz.2 m (hm.trans_le hM)⟩
  have hQ0 : ν.restrict S (⋂ M, Q M) = 0 := by
    refine measure_mono_null ?_ hz
    intro z hz hc
    obtain ⟨m, h1, h2⟩ := hc (mem_iInter.1 hz 0).1
    obtain ⟨n, hn⟩ := (mem_iInter.1 hz (m+1)).2 m (Nat.lt_succ_self m) h1
    exact hn ((h2 n).mono fun j hj h3 => hj.elim (not_le.2 h3.1) h3.2)
  obtain ⟨M, hM⟩ : ∃ M, ν.restrict S (Q M) ≤ ε := by
    have h1 := tendsto_measure_iInter_atTop (μ := ν.restrict S) hQm hQa ⟨0, measure_ne_top _ _⟩
    rw [hQ0] at h1
    exact (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  -- no code below M is certified by its first N bits
  let C : ℕ → (Z → X) → Set Z := fun N φ => {z | r z ∈ D ∧ ∀ m < M, κ (r z) ∈ T.base m k →
    ∃ n < N, 1 / 2 < f (φ z) (T.bit m n) ∧ κ (r z) ∉ T.ok m n}
  have hC (N : ℕ) : ν.restrict S (C N F) ≤ ε + ε := by
    let I := Finset.range M ×ˢ Finset.range N
    let box : Finset (ℕ × ℕ) → Set R × Set X := fun σ =>
      (D ∩ (⋂ p ∈ σ, (κ ⁻¹' T.ok p.1 p.2)ᶜ) ∩ ⋂ m ∈ Finset.range M, ((κ ⁻¹' T.base m k)ᶜ ∪ {_s | ∃ n, (m,n) ∈ σ}),
        ⋂ p ∈ σ, {x | 1 / 2 < f x (T.bit p.1 p.2)})
    let l : List (Set R × Set X) := I.powerset.toList.map box
    have hl (φ : Z → X) : hits l r φ = C N φ := by
      ext z
      constructor
      · rintro ⟨p, hp, h1, h3⟩
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hp
        have hσ' := Finset.mem_powerset.1 (Finset.mem_toList.1 hσ)
        refine ⟨h1.1.1, fun m hm hb => ?_⟩
        obtain ⟨n, hn⟩ := (mem_iInter₂.1 h1.2 m (Finset.mem_range.2 hm)).resolve_left fun h4 => h4 hb
        exact ⟨n, Finset.mem_range.1 (Finset.mem_product.1 (hσ' hn)).2, mem_iInter₂.1 h3 _ hn, mem_iInter₂.1 h1.1.2 _ hn⟩
      · rintro ⟨h1, h3⟩
        let σ := I.filter fun p => 1 / 2 < f (φ z) (T.bit p.1 p.2) ∧ κ (r z) ∉ T.ok p.1 p.2
        refine ⟨box σ, List.mem_map.2 ⟨σ, Finset.mem_toList.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩,
          ⟨⟨h1, mem_iInter₂.2 fun p hp => (Finset.mem_filter.1 hp).2.2⟩, mem_iInter₂.2 fun m hm => ?_⟩,
          mem_iInter₂.2 fun p hp => (Finset.mem_filter.1 hp).2.1⟩
        by_cases hb : κ (r z) ∈ T.base m k
        · obtain ⟨n, hn, h4⟩ := h3 m (Finset.mem_range.1 hm) hb
          exact Or.inr ⟨n, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hm, Finset.mem_range.2 hn⟩, h4⟩⟩
        · exact Or.inl hb
    have hbox : Boxes l := by
      intro p hp
      obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨(hD.inter (.biInter (Finset.countable_toSet σ) fun p _ => (hκ (T.ok_meas p.1 p.2)).compl)).inter
        (.biInter (Finset.countable_toSet _) fun m _ => (hκ (T.base_meas m k)).compl.union (.const _)),
        isOpen_biInter_finset fun p _ => isOpen_Ioi.preimage (hf _)⟩
    rw [← hl]
    refine h.hits_le hbox ?_
    have h1 := small_of_limsup h (C := fun j => hits l r (G j)) (fun j => hits_null hbox h.read (h.stage j)) (Q := Q M)
      (fun z hz => ?_) hε
    · exact h1.mono fun j hj => hj.trans (add_le_add hM le_rfl)
    · by_cases hzD : r z ∈ D
      · have h2 : ∃ m < M, κ (r z) ∈ T.base m k ∧ ∀ n, ∀ᶠ j in atTop, ¬ (1 / 2 < f (G j z) (T.bit m n) ∧ κ (r z) ∉ T.ok m n) := by
          by_contra hn
          refine hz ⟨hzD, fun m hm hb => ?_⟩
          by_contra hn'
          exact hn ⟨m, hm, hb, fun n => not_frequently.1 fun h3 => hn' ⟨n, h3⟩⟩
        obtain ⟨m, hm, hb, h3⟩ := h2
        filter_upwards [(Finset.eventually_all (Finset.range N)).2 fun n _ => h3 n] with j hj hc
        rw [hl] at hc
        obtain ⟨n, hn, h4⟩ := hc.2 m hm hb
        exact hj n (Finset.mem_range.2 hn) h4
      · exact .of_forall fun j hc => by rw [hl] at hc; exact hzD hc.1
  have hCmono : Monotone fun N => C N F := fun N N' hN z hz => ⟨hz.1, fun m hm hb => by
    obtain ⟨n, hn, h4⟩ := hz.2 m hm hb; exact ⟨n, hn.trans_le hN, h4⟩⟩
  have hU : ν.restrict S (⋃ N, C N F) ≤ ε + ε := by
    rw [hCmono.measure_iUnion]; exact iSup_le hC
  refine (measure_mono ?_).trans (hU.trans ?_)
  · intro z hz
    rw [mem_ofPred_eq, Classical.not_imp] at hz
    obtain ⟨hzD, hn⟩ := hz
    have h1 : ∀ m, κ (r z) ∈ T.base m k → ∃ n, 1 / 2 < f (F z) (T.bit m n) ∧ κ (r z) ∉ T.ok m n := by
      intro m hb
      by_contra hc
      push Not at hc
      refine hn ⟨m, hb, fun n => ?_⟩
      by_cases h2 : 1 / 2 < f (F z) (T.bit m n)
      · exact Or.inr (hc n h2)
      · exact Or.inl ((not_lt.1 h2).trans_lt hhalf)
    choose! n hn using h1
    refine mem_iUnion.2 ⟨(Finset.range M).sup n + 1, hzD, fun m hm hb => ⟨n m, ?_, hn m hb⟩⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_range.2 hm))
  · push_cast
    calc ε + ε ≤ ε + ε + ε := le_self_add
      _ = 3 * ε := by ring

/-- **The limit step.** `H k` is the event that buffer k is fine enough for the content. -/
theorem rule_reads (h : Stable ν E S r G F) {K : Type} [MeasurableSpace K] (T : Rule K)
    {κ : R → K} (hκ : Measurable κ) {f : X → ℕ → ℝ≥0∞} (hf : ∀ n, Continuous fun x => f x n) {D : Set R} (hD : MeasurableSet D)
    (val : ℕ → ℕ) {W : ℕ → ℕ → Z → ℝ≥0∞} (hW : ∀ k j, AEMeasurable (W k j) ν) {Y : R → ℝ≥0∞} (hY : Measurable Y)
    (hup : ∀ᵐ z ∂ν.restrict S, ∀ k, limsup (fun j => W k j z) atTop ≤ Y (r z))
    (hlow : ∀ᵐ z ∂ν.restrict S, Y (r z) ≤ ⨆ k, liminf (fun j => W k j z) atTop)
    (hbelow : ∀ᵐ z ∂ν.restrict S, r z ∈ D → ∀ m k, κ (r z) ∈ T.base m k → ∃ N, ∀ᶠ j in atTop,
      T.Cert N m (κ (r z)) (f (G j z)) → f (G j z) (val m) ≤ W k j z)
    (habove : ∀ k', ∃ k₁, ∀ k ≥ k₁, ∀ᵐ z ∂ν.restrict S, r z ∈ D → ∀ m, κ (r z) ∈ T.base m k → ∃ N, ∀ᶠ j in atTop,
      T.Cert N m (κ (r z)) (f (G j z)) → W k' j z ≤ f (G j z) (val m))
    {H : ℕ → Set K} (hH : ∀ k, MeasurableSet (H k)) (hHe : ∀ᵐ z ∂ν.restrict S, r z ∈ D → ∃ k₀, ∀ k ≥ k₀, κ (r z) ∈ H k)
    (hfine : ∀ k, ∀ᵐ z ∂ν.restrict S, r z ∈ D → κ (r z) ∈ H k → ∃ m, κ (r z) ∈ T.base m k ∧
      ∀ n, ∀ᶠ j in atTop, f (G j z) (T.bit m n) ≤ 1 / 2 ∨ κ (r z) ∈ T.ok m n) :
    ∀ᵐ z ∂ν.restrict S, r z ∈ D → T.value val (κ (r z),f (F z)) = Y (r z) := by
  have hfG (j n : ℕ) : AEMeasurable (fun z => f (G j z) n) ν := ((hf n).measurable.comp (h.stage j)).aemeasurable
  have h1 : ∀ᵐ z ∂ν.restrict S, ∀ m k, z ∈ {z | r z ∈ D ∧ (κ (r z),f (F z)) ∈ T.Vis m k} → f (F z) (val m) ≤ Y (r z) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun k => ?_
    refine upper h hY (hf (val m)) (hW k) (secure_rule h T hκ hf hD m k (fun j => nullMeasurableSet_lt (hW k j) (hfG j _)) ?_)
      (hup.mono fun z hz => hz k)
    filter_upwards [hbelow] with z hz h3 h4
    obtain ⟨N, hN⟩ := hz h3 m k h4
    exact ⟨N, hN.mono fun j hj hc => not_lt.2 (hj hc)⟩
  have h2 : ∀ᵐ z ∂ν.restrict S, z ∈ {z | r z ∈ D} → ∃ k₀, ∀ k ≥ k₀, ∃ m, z ∈ {z | r z ∈ D ∧ (κ (r z),f (F z)) ∈ T.Vis m k} := by
    have h3 := ae_all_iff.2 fun k => fine_rule h T hκ hf (hD.inter (hκ (hH k))) k (by
      filter_upwards [hfine k] with z hz h4 using hz h4.1 h4.2)
    filter_upwards [hHe, h3] with z h4 h5 h6
    exact (h4 h6).imp fun k₀ h7 k hk => (h5 k ⟨h6, h7 k hk⟩).imp fun m hm => ⟨h6, hm⟩
  have h3 := lower h hY (f := fun m x => f x (val m)) (fun m => hf (val m)) hW
    (V := fun m k => {z | r z ∈ D ∧ (κ (r z),f (F z)) ∈ T.Vis m k}) (Prot := {z | r z ∈ D})
    (fun k' => by
      obtain ⟨k₁, hk₁⟩ := habove k'
      refine ⟨k₁, fun k hk m => secure_rule h T hκ hf hD m k (fun j => nullMeasurableSet_lt (hfG j _) (hW k' j)) ?_⟩
      filter_upwards [hk₁ k hk] with z hz h3 h4
      obtain ⟨N, hN⟩ := hz h3 m h4
      exact ⟨N, hN.mono fun j hj hc => not_lt.2 (hj hc)⟩) h2 hlow
  filter_upwards [h1, h3] with z a b hz
  refine le_antisymm (iSup_le fun k => iSup_le fun m => iSup_le fun hm => a m k ⟨hz, hm⟩) ((b hz).trans ?_)
  exact iSup_mono fun k => iSup_mono fun m => iSup_mono' fun hm => ⟨hm.2, le_rfl⟩

end CriticalFK.P1948
#print axioms CriticalFK.P1948.rule_reads
