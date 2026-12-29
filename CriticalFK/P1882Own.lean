import CriticalFK.P1882Pool
import CriticalFK.P1289Readers
import CriticalFK.P1825Plan

/-! P1882: the labels of the pool of the disk in the limit: irrational, dense, different from all labels of the entry. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1882
open I01 S48 P559 P1825

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- **Null events**: a set which lies in rare open sets, for each bound. -/
theorem pool_null (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i l : ℕ) {S : Set Pairs}
    (hS : ∀ t : ℝ≥0, 0 < t → ∃ A n, IsOpen A ∧ S ⊆ A ∧ Rare n t A) :
    ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → 0 < P1785.per (localInput c b x).1 i →
      (own (localInput c b x).1 i, ((localInput c b x).2 i).2.2.1 l) ∉ S := by
  have hm := P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  refine Measure.ae_sum_iff.2 fun bound => ?_
  obtain ⟨C, hC, h⟩ := pool_finite hp.1 F c b bound i l hm
  have key : ∀ q : ℕ, ∀ᵐ x ∂limitChartJoint p L c bound, ¬ ((x.2.2.2.1 (some b) i).1 = false ∧
        1 / ((q : ℝ) + 1) < P1785.per (x.2.1 b).2 i ∧ (own (x.2.1 b).2 i, (x.2.2.2.1 (some b) i).2.2.1 l) ∈ S) := fun q => by
    refine measure_eq_zero_iff_ae_notMem.1 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
    rw [zero_add]
    obtain ⟨A, n, hA, hSA, hr⟩ := hS (ε / (C.toNNReal + 1)) (by positivity)
    have h1 := h A hA (1 / ((q : ℝ) + 1)) (by positivity) n _ hr
    have h2 : ((ε / (C.toNNReal + 1) : ℝ≥0) : ℝ≥0∞) * C ≤ ε := by
      rw [← ENNReal.coe_toNNReal hC, ← ENNReal.coe_mul, ENNReal.coe_le_coe, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_right (by simp) ε
    refine (measure_mono ?_).trans (P1295.joint_open_le hp hm bound (isOpen_reads c b i l hA (1 / ((q : ℝ) + 1)))
      ENNReal.coe_ne_top (h1.mono fun j hj => hj.trans h2))
    exact fun x ⟨a1, a2, a3⟩ => ⟨a1, a2, hSA a3⟩
  filter_upwards [ae_all_iff.2 key] with x hx h1 h2 h3
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt h2
  exact hx q ⟨h1, hq, h3⟩

/-- Two values near each other. -/
def Near (ε : ℝ) : Set ((Unit ⊕ ℝ) × (Unit ⊕ ℝ)) := Prod.map Sum.inr Sum.inr '' {w : ℝ × ℝ | |w.1 - w.2| < ε}

theorem isOpen_near (ε : ℝ) : IsOpen (Near ε) :=
  (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.inr).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

theorem rare_near {ε : ℝ} (hε : 0 < ε) (j : ℕ) (f : (Unit ⊕ ℝ) → Unit ⊕ ℝ) :
    Rare ⌈1 / ε⌉₊ (ENNReal.ofReal (3 * ε)) {w : Pairs | (w.1 j, f w.2) ∈ Near ε} := by
  intro C hC hn y
  have hC' : (0 : ℝ) < C.1 := by exact_mod_cast hC
  have h1 : 1 / (C.1 : ℝ) ≤ ε := by
    have : 1 / ε ≤ C.1 := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hC']; rw [div_le_iff₀ hε] at this; linarith
  cases hy : f y with
  | inl u =>
    refine le_trans (le_of_eq (measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty)) zero_le
    obtain ⟨⟨a, a'⟩, -, h2⟩ := hv
    rw [hy] at h2
    exact Sum.inr_ne_inl (Prod.ext_iff.1 h2).2
  | inr y' =>
    refine (measure_mono (t := {v | |fillLabels C v j - y'| < ε}) fun v hv => ?_).trans ((fill_near C hC j y' ε).trans ?_)
    · obtain ⟨⟨a, a'⟩, h3, h2⟩ := hv
      rw [hy] at h2
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
      obtain rfl := Sum.inr.inj e1
      obtain rfl := Sum.inr.inj e2
      exact h3
    · exact ENNReal.ofReal_le_ofReal (by linarith)

theorem small_const (t : ℝ≥0) (ht : 0 < t) : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (3 * ε) ≤ t := by
  refine ⟨t / 3, by positivity, ?_⟩
  rw [show 3 * ((t : ℝ) / 3) = t by ring, ENNReal.ofReal_coe_nnreal]

theorem Rare.mono {n : ℕ} {t t' : ℝ≥0∞} {A : Set Pairs} (h : Rare n t A) (ht : t ≤ t') : Rare n t' A := fun C h1 h2 y => (h C h1 h2 y).trans ht

/-- The three clauses on the labels of the pool. -/
theorem own_ae (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → 0 < P1785.per (localInput c b x).1 i →
      (∀ j, ∃ y, own (localInput c b x).1 i j = .inr y ∧ Irrational y) ∧
      (∀ a b' : ℝ, 0 ≤ a → a < b' → b' ≤ 1 → ∃ j y, own (localInput c b x).1 i j = .inr y ∧ a < y ∧ y < b') ∧
      ∀ j m y, own (localInput c b x).1 i j = .inr y → ((localInput c b x).2 i).2.2.1 m ≠ .inr y := by
  have h1 : ∀ j, ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → 0 < P1785.per (localInput c b x).1 i →
      (own (localInput c b x).1 i, ((localInput c b x).2 i).2.2.1 0) ∉ {w : Pairs | w.1 j = .inl ()} := fun j => by
    refine pool_null hp c hc b i 0 fun t _ => ⟨_, 0, ?_, Subset.rfl, fun C _ _ y => ?_⟩
    · have : IsOpen ({.inl ()} : Set (Unit ⊕ ℝ)) := by
        rw [← image_singleton]; exact isOpenMap_inl _ (isOpen_discrete _)
      exact this.preimage (by fun_prop : Continuous fun w : Pairs => w.1 j)
    · refine le_trans (le_of_eq (measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty)) zero_le
      exact Sum.inr_ne_inl (show (Sum.inr (fillLabels C v j) : Unit ⊕ ℝ) = .inl () from hv)
  have h2 : ∀ (j : ℕ) (q : ℚ), ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → 0 < P1785.per (localInput c b x).1 i →
      (own (localInput c b x).1 i, ((localInput c b x).2 i).2.2.1 0) ∉ {w : Pairs | w.1 j = .inr (q : ℝ)} := fun j q => by
    refine pool_null hp c hc b i 0 fun t ht => ?_
    obtain ⟨ε, hε, h⟩ := small_const t ht
    refine ⟨_, _, (isOpen_near ε).preimage (by fun_prop : Continuous fun w : Pairs => (w.1 j, (.inr (q : ℝ) : Unit ⊕ ℝ))), fun w hw => ?_,
      (rare_near hε j fun _ => .inr (q : ℝ)).mono h⟩
    exact ⟨((q : ℝ), (q : ℝ)), by simpa using hε, Prod.ext (show _ = w.1 j from hw.symm) rfl⟩
  have h3 : ∀ q : ℕ × ℕ, ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → 0 < P1785.per (localInput c b x).1 i →
      (own (localInput c b x).1 i, ((localInput c b x).2 i).2.2.1 q.2) ∉ {w : Pairs | ∃ y, w.1 q.1 = .inr y ∧ w.2 = .inr y} := fun q => by
    refine pool_null hp c hc b i q.2 fun t ht => ?_
    obtain ⟨ε, hε, h⟩ := small_const t ht
    refine ⟨_, _, (isOpen_near ε).preimage (by fun_prop : Continuous fun w : Pairs => (w.1 q.1, w.2)), fun w ⟨y, e1, e2⟩ => ?_,
      (rare_near hε q.1 id).mono h⟩
    exact ⟨(y, y), by simpa using hε, Prod.ext e1.symm e2.symm⟩
  have h4 : ∀ q : {q : ℚ × ℚ // 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1}, ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false →
      0 < P1785.per (localInput c b x).1 i → (own (localInput c b x).1 i, ((localInput c b x).2 i).2.2.1 0) ∉
        {w : Pairs | ∀ j, w.1 j ∉ (Sum.inr '' Icc (q.1.1 : ℝ) q.1.2 : Set (Unit ⊕ ℝ))} := fun ⟨⟨a, b'⟩, ha, hab, hb⟩ => by
    dsimp only at ha hab hb ⊢
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℝ) < b' := by exact_mod_cast hab
    have hb' : (b' : ℝ) ≤ 1 := by exact_mod_cast hb
    refine pool_null hp c hc b i 0 fun t ht => ?_
    have hlim : Tendsto (fun N => ENNReal.ofReal (1 - (b' - a) / 2) ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.ofReal_lt_one]; linarith)
    obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (show (0 : ℝ≥0∞) < t by exact_mod_cast ht)).exists
    refine ⟨{w : Pairs | ∀ j < N, w.1 j ∉ (Sum.inr '' Icc (a : ℝ) b' : Set (Unit ⊕ ℝ))}, ⌈2 / ((b' : ℝ) - a)⌉₊, ?_, fun w hw j _ => hw j, fun C hC hn y => ?_⟩
    · have hcl : IsClosed (Sum.inr '' Icc (a : ℝ) b' : Set (Unit ⊕ ℝ)) := IsClosedEmbedding.inr.isClosedMap _ isClosed_Icc
      have e : {w : Pairs | ∀ j < N, w.1 j ∉ (Sum.inr '' Icc (a : ℝ) b' : Set (Unit ⊕ ℝ))} =
          ⋂ j ∈ Finset.range N, (fun w : Pairs => w.1 j) ⁻¹' (Sum.inr '' Icc (a : ℝ) b')ᶜ := by ext w; simp
      rw [e]
      exact isOpen_biInter_finset fun j _ => hcl.isOpen_compl.preimage (by fun_prop)
    · have hC' : (0 : ℝ) < C.1 := by exact_mod_cast hC
      have h5 : 1 / (C.1 : ℝ) ≤ (b' - a) / 2 := by
        have : 2 / ((b' : ℝ) - a) ≤ C.1 := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        rw [div_le_iff₀ hC']; rw [div_le_iff₀ (by linarith)] at this; linarith
      refine (measure_mono fun v hv j hj hm => ?_).trans ((fill_miss C hC ha' hb' hab' h5 N).trans hN.le)
      exact hv j hj ⟨_, hm, rfl⟩
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun j => ae_all_iff.2 (h2 j), ae_all_iff.2 h3, ae_all_iff.2 h4] with x a1 a2 a3 a4 hm hper
  have real : ∀ j, ∃ y, own (localInput c b x).1 i j = .inr y := fun j => by
    cases h : own (localInput c b x).1 i j with
    | inl u => exact (a1 j hm hper h).elim
    | inr y => exact ⟨y, rfl⟩
  refine ⟨fun j => ?_, fun a b' ha hab hb => ?_, fun j m y e1 e2 => a3 (j, m) hm hper ⟨y, e1, e2⟩⟩
  · obtain ⟨y, hy⟩ := real j
    refine ⟨y, hy, ?_⟩
    rintro ⟨q, rfl⟩
    exact a2 j q hm hper hy
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn hab
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn r1
    have h := a4 ⟨(q, r), by exact_mod_cast (ha.trans q1.le), by exact_mod_cast q2, by exact_mod_cast (r2.le.trans hb)⟩ hm hper
    simp only [not_forall, not_not] at h
    obtain ⟨j, y, ⟨y1, y2⟩, h⟩ := h
    exact ⟨j, y, h.symm, q1.trans_le y1, y2.trans_lt r2⟩

end CriticalFK.P1882
