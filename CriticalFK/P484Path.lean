import CriticalFK.S48DefsNear
import CriticalFK.P484Clock
import CriticalFK.P145Selection
import CriticalFK.P165Path
import MoT.Pf.S18_N7ma

/-! P484: nearness of the length paths is an event. The points of the change of time may be taken from a
countable family of Borel functions of the limit path (a dense sequence and the jump times); what is left is
"for all times of an interval", a projection. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S07 S48

/-- The candidates: a dense sequence and the jump times. -/
def cand (n : ℕ) (v : CornerPath) : ℝ≥0 :=
  if n % 2 = 0 then TopologicalSpace.denseSeq ℝ≥0 (n / 2) else (P142.code (jumpEnumeration v (n / 2))).2.1

theorem measurable_cand (n : ℕ) : Measurable (cand n) := by
  unfold cand
  split_ifs
  · exact measurable_const
  · exact (P142.measurable_code _).snd.fst

theorem exists_dense {a b : ℝ≥0} (h : a < b) : ∃ n, a < TopologicalSpace.denseSeq ℝ≥0 n ∧
    TopologicalSpace.denseSeq ℝ≥0 n < b := by
  obtain ⟨_, h1, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo a b) isOpen_Ioo
    (nonempty_Ioo.2 h)
  exact ⟨n, h1⟩

/-- A time can be moved a little to the left to a candidate. -/
theorem cand_shift (v : CornerPath) {b t : ℝ≥0} (hb : b < t) (ht : (t : ℝ≥0∞) < v.1) {A : Set (ℝ × ℝ)}
    (hA : IsOpen A) (hv : v.2.val t ∈ A) :
    ∃ n, b < cand n v ∧ cand n v ≤ t ∧ ∀ u, cand n v ≤ u → u ≤ t → v.2.val u ∈ A := by
  by_cases h : ∃ a, sideJump v a t ≠ 0
  · obtain ⟨a, ha⟩ := h
    have hj : IsJump v (t, a) := ⟨(zero_le (a := b)).trans_lt hb, ht, ha⟩
    obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 hj
    have e : cand (2 * n + 1) v = t := by
      unfold cand
      rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega, hn]
      rfl
    refine ⟨2 * n + 1, by rwa [e], e.le, fun u h1 h2 => ?_⟩
    rw [e] at h1
    rwa [le_antisymm h2 h1]
  · push Not at h
    have h1 : Function.leftLim v.2.val t = v.2.val t := by
      rw [P145.leftLim_pair]
      exact Prod.ext (sub_eq_zero.1 (h .left)).symm (sub_eq_zero.1 (h .right)).symm
    have h2 : Tendsto v.2.val (𝓝[<] t) (𝓝 (v.2.val t)) := by
      have := v.2.property.tendsto_nhdsLT_leftLim t
      rwa [h1] at this
    obtain ⟨c, hc, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb).1 (h2 (hA.mem_nhds hv))
    obtain ⟨n, h4, h5⟩ := exists_dense (max_lt hb hc)
    have e : cand (2 * n) v = TopologicalSpace.denseSeq ℝ≥0 n := by
      unfold cand
      rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]
    refine ⟨2 * n, by rw [e]; exact (le_max_left _ _).trans_lt h4, by rw [e]; exact h5.le, fun u h6 h7 => ?_⟩
    rw [e] at h6
    rcases h7.lt_or_eq with h8 | rfl
    · exact h3 ⟨((le_max_right _ _).trans_lt h4).trans_le h6, h8⟩
    · exact hv

section
variable (ε : ℝ) (dt : ℝ≥0) (p : ℕ → ℝ × ℝ)

/-- The clause of `PathNear` for a step path. -/
def StepNear (v : CornerPath) : Prop :=
  ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε ∧
    ∃ l : ℝ≥0 ≃o ℝ≥0, ∀ t ≤ h, |(l t : ℝ) - t| < ε ∧ dist (p ⌊l t / dt⌋₊) (v.2.val t) < ε

def tau (c : ℕ → ℕ) (v : CornerPath) (i : ℕ) : ℝ≥0 := if i = 0 then 0 else cand (c i) v

theorem measurable_tau (c : ℕ → ℕ) (i : ℕ) : Measurable fun v => tau c v i := by
  unfold tau; split_ifs
  · exact measurable_const
  · exact measurable_cand _

/-- The same with finitely many points. -/
def FiniteNear (M : ℕ) (c : ℕ → ℕ) (n : ℕ) (v : CornerPath) : Prop :=
  let h := TopologicalSpace.denseSeq ℝ≥0 n
  ((h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε) ∧
  (∀ i, i < M → tau c v i < tau c v (i + 1)) ∧ tau c v M < h ∧
  (∀ i, i ≤ M → |(((i : ℝ≥0) * dt : ℝ≥0) : ℝ) - tau c v i| < ε) ∧
  (∀ i, i < M → ∀ t, tau c v i ≤ t → t < tau c v (i + 1) → dist (p i) (v.2.val t) < ε) ∧
  (∀ t, tau c v M ≤ t → t ≤ h → dist (p M) (v.2.val t) < ε) ∧
  ∃ y : ℝ≥0, (M : ℝ≥0) * dt < y ∧ y < ((M + 1 : ℕ) : ℝ≥0) * dt ∧ |(y : ℝ) - h| < ε

variable {ε dt p}

theorem floor_of (hd : 0 < dt) {i : ℕ} {x : ℝ≥0} (h1 : (i : ℝ≥0) * dt ≤ x) (h2 : x < ((i + 1 : ℕ) : ℝ≥0) * dt) :
    ⌊x / dt⌋₊ = i := by
  rw [Nat.floor_eq_iff zero_le, le_div_iff₀ hd, div_lt_iff₀ hd]
  exact ⟨h1, by exact_mod_cast h2⟩

theorem mem_floor (hd : 0 < dt) (x : ℝ≥0) : (⌊x / dt⌋₊ : ℝ≥0) * dt ≤ x ∧ x < ((⌊x / dt⌋₊ + 1 : ℕ) : ℝ≥0) * dt := by
  rw [← le_div_iff₀ hd, ← div_lt_iff₀ hd]
  exact ⟨Nat.floor_le zero_le, by exact_mod_cast Nat.lt_floor_add_one (x / dt)⟩

theorem stepNear_of_finite (hε : 0 < ε) (hd : 0 < dt) {M : ℕ} {c : ℕ → ℕ} {n : ℕ} {v : CornerPath}
    (H : FiniteNear ε dt p M c n v) : StepNear ε dt p v := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, y, h9, h10, h11⟩ := H
  set h := TopologicalSpace.denseSeq ℝ≥0 n
  have hs : StrictMono fun i : ℕ => (i : ℝ≥0) * dt := fun i j hij =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hd
  obtain ⟨l, a1, a2⟩ := exists_clock (s := fun i : ℕ => (i : ℝ≥0) * dt) (τ := tau c v) hε (by simp) (by simp [tau]) hs M h4 h6
  obtain ⟨l', b1, b2, b3⟩ := extend (l := l) h5 (w := y) (by rw [a1 M le_rfl]; exact h9) (a2 _ le_rfl) h11
  refine ⟨h, h1, h2, h3, l', fun t ht => ?_⟩
  rcases le_or_gt (tau c v M) t with hM | hM
  · refine ⟨b3 t hM ht, ?_⟩
    have e : ⌊l' t / dt⌋₊ = M := by
      refine floor_of hd ?_ (lt_of_le_of_lt ?_ h10)
      · rw [← a1 M le_rfl, ← b1 _ le_rfl]; exact l'.monotone hM
      · rw [← b2]; exact l'.monotone ht
    rw [e]; exact h8 t hM ht
  · rw [b1 t hM.le]
    refine ⟨a2 t hM.le, ?_⟩
    have hex : ∃ i, t < tau c v i := ⟨M, hM⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have := Nat.find_spec hex
      rw [h0] at this
      exact not_lt_zero (this.trans_eq (by simp [tau]))
    have k1 : t < tau c v (k + 1) := hk ▸ Nat.find_spec hex
    have k2 : tau c v k ≤ t := not_lt.1 (Nat.find_min hex (by omega))
    have k3 : k + 1 ≤ M := hk ▸ Nat.find_min' hex hM
    have e : ⌊l t / dt⌋₊ = k := by
      refine floor_of hd ?_ ?_
      · rw [← a1 k (by omega)]; exact l.monotone k2
      · rw [← a1 (k + 1) k3]; exact l.strictMono k1
    rw [e]; exact h7 k (by omega) t k2 k1

theorem finite_of_stepNear (hd : 0 < dt) {v : CornerPath}
    (H : StepNear ε dt p v) : ∃ (M : ℕ) (c : ℕ →₀ ℕ) (n : ℕ), FiniteNear ε dt p M c n v := by
  obtain ⟨h, h1, h2, h3, l, hl⟩ := H
  set M := ⌊l h / dt⌋₊ with hM
  obtain ⟨m1, m2⟩ := mem_floor hd (l h)
  rw [← hM] at m1 m2
  have hrc : Tendsto v.2.val (𝓝[>] h) (𝓝 (v.2.val h)) := v.2.property.isRightContinuous h
  -- a slightly larger final time from the dense sequence
  have q1 : ∀ᶠ u : ℝ≥0 in 𝓝[>] h, (u : ℝ≥0∞) < v.1 :=
    nhdsWithin_le_nhds ((ENNReal.continuous_coe.tendsto h).eventually (gt_mem_nhds h1))
  have q2 : ∀ᶠ u in 𝓝[>] h, perimeter v u < ε :=
    ((continuous_fst.add continuous_snd).tendsto _ |>.comp hrc).eventually (gt_mem_nhds h3)
  have q3 : ∀ᶠ u in 𝓝[>] h, |(l u : ℝ) - u| < ε := by
    have hc : Continuous fun u : ℝ≥0 => |(l u : ℝ) - u| :=
      ((NNReal.continuous_coe.comp l.continuous).sub NNReal.continuous_coe).abs
    exact nhdsWithin_le_nhds ((hc.tendsto h).eventually (gt_mem_nhds (hl h le_rfl).1))
  have q4 : ∀ᶠ u in 𝓝[>] h, l u < ((M + 1 : ℕ) : ℝ≥0) * dt :=
    nhdsWithin_le_nhds ((l.continuous.tendsto h).eventually (gt_mem_nhds m2))
  have q5 : ∀ᶠ u in 𝓝[>] h, dist (p M) (v.2.val u) < ε :=
    ((continuous_const.dist continuous_id).tendsto _ |>.comp hrc).eventually (gt_mem_nhds (hl h le_rfl).2)
  obtain ⟨r, hr, hq⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one h)).1
    (q1.and (q2.and (q3.and (q4.and q5))))
  obtain ⟨n, n1, n2⟩ := exists_dense hr
  set h' := TopologicalSpace.denseSeq ℝ≥0 n
  obtain ⟨r1, r2, r3, r4, -⟩ := hq ⟨n1, n2⟩
  -- the real points
  let σ : ℕ → ℝ≥0 := fun i => l.symm ((i : ℝ≥0) * dt)
  have hσ (i : ℕ) : l (σ i) = (i : ℝ≥0) * dt := l.apply_symm_apply _
  have hσm : StrictMono σ := fun i j hij => l.symm.strictMono (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hd)
  have hσh : ∀ i ≤ M, σ i ≤ h := fun i hi => by
    rw [← l.le_iff_le, hσ]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) zero_le).trans m1
  have hfl : ∀ i t, σ i ≤ t → t < σ (i + 1) → ⌊l t / dt⌋₊ = i := fun i t a b => by
    refine floor_of hd ?_ ?_
    · rw [← hσ]; exact l.monotone a
    · rw [← hσ]; exact l.strictMono b
  have key : ∀ i, ∃ k, i + 1 ≤ M → σ i < cand k v ∧ cand k v ≤ σ (i + 1) ∧
      ((((i + 1 : ℕ) : ℝ≥0) * dt : ℝ≥0) : ℝ) - ε < cand k v ∧
      ∀ u, cand k v ≤ u → u ≤ σ (i + 1) → dist (p (i + 1)) (v.2.val u) < ε := fun i => by
    by_cases hi : i + 1 ≤ M
    · have a1 := hl _ (hσh _ hi)
      rw [hfl _ _ le_rfl (hσm (Nat.lt_succ_self _)), hσ] at a1
      have a2 : max (σ i) (Real.toNNReal ((((i + 1 : ℕ) : ℝ≥0) * dt : ℝ≥0) - ε)) < σ (i + 1) := by
        refine max_lt (hσm (Nat.lt_succ_self _)) ?_
        have a3 : 0 < σ (i + 1) := zero_le.trans_lt (hσm (Nat.succ_pos i))
        have := (abs_lt.1 a1.1).2
        rw [← Real.toNNReal_coe (r := σ (i + 1))]
        exact (Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast a3)).2 (by linarith)
      obtain ⟨k, k1, k2, k3⟩ := cand_shift v a2 (lt_of_le_of_lt (by exact_mod_cast hσh _ hi) h1)
        (A := {z | dist (p (i + 1)) z < ε}) (isOpen_lt (by fun_prop) continuous_const) a1.2
      refine ⟨k, fun _ => ⟨(le_max_left _ _).trans_lt k1, k2, ?_, k3⟩⟩
      have := (le_max_right _ _).trans_lt k1
      exact lt_of_le_of_lt (Real.le_coe_toNNReal _) (by exact_mod_cast this)
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using key
  let c' : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range (M + 1)) (fun i => if i ≤ M then c (i - 1) else 0)
    fun i hi => by
      by_contra h0
      exact hi (ite_eq_right fun h => h0 (Finset.mem_range.2 (by omega)))
  have t0 : tau c' v 0 = 0 := by simp [tau]
  have ts : ∀ i, i + 1 ≤ M → tau c' v (i + 1) = cand (c i) v := fun i hi => by
    unfold tau
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    congr 1
    change (if i + 1 ≤ M then c (i + 1 - 1) else 0) = c i
    rw [ite_eq_left hi]; rfl
  have s0 : σ 0 = 0 := by
    have : l (σ 0) = l 0 := by
      rw [hσ, show l 0 = 0 from l.map_bot]; simp
    exact l.injective this
  have tle : ∀ i ≤ M, tau c' v i ≤ σ i := fun i hi => by
    rcases i with _ | i
    · rw [t0]; exact zero_le
    · rw [ts i hi]; exact (hc i hi).2.1
  have tgt : ∀ i, i + 1 ≤ M → σ i < tau c' v (i + 1) := fun i hi => by rw [ts i hi]; exact (hc i hi).1
  have tnear : ∀ i ≤ M, ∀ u, tau c' v i ≤ u → u ≤ σ i → dist (p i) (v.2.val u) < ε := fun i hi u a b => by
    rcases i with _ | i
    · have hu : u = 0 := le_antisymm (b.trans_eq s0) zero_le
      subst hu
      have := (hl 0 zero_le).2
      rwa [hfl 0 0 (s0.le) (s0 ▸ hσm Nat.zero_lt_one)] at this
    · rw [ts i hi] at a; exact (hc i hi).2.2.2 u a b
  refine ⟨M, c', n, ⟨r1, ?_, r2⟩, fun i hi => (tle i hi.le).trans_lt (tgt i hi), ?_, fun i hi => ?_, fun i hi t a b => ?_,
    fun t a b => ?_, l h', m1.trans_lt (l.strictMono n1), r4, r3⟩
  · have : (h : ℝ) < h' := by exact_mod_cast n1
    linarith
  · exact ((tle M le_rfl).trans (hσh M le_rfl)).trans_lt n1
  · rcases i with _ | i
    · have := (hl 0 zero_le).1
      rw [t0]; simpa using (abs_nonneg _).trans_lt this
    · rw [ts i hi]
      obtain ⟨-, k2, k3, -⟩ := hc i hi
      have a1 := (abs_lt.1 (hl _ (hσh _ hi)).1).1
      rw [hσ] at a1
      have k2' : ((cand (c i) v : ℝ≥0) : ℝ) ≤ σ (i + 1) := by exact_mod_cast k2
      rw [abs_lt]; constructor <;> linarith
  · rcases le_or_gt t (σ i) with h0 | h0
    · exact tnear i hi.le t a h0
    · have b' := b.trans_le (tle (i + 1) hi)
      have := (hl t (b'.le.trans (hσh _ hi))).2
      rwa [hfl i t h0.le b'] at this
  · rcases le_or_gt t (σ M) with h0 | h0
    · exact tnear M le_rfl t a h0
    · rcases le_or_gt t h with h5 | h5
      · have := (hl t h5).2
        rwa [floor_of hd (by rw [← hσ]; exact l.monotone h0.le) ((l.monotone h5).trans_lt m2)] at this
      · exact (hq ⟨h5, b.trans_lt n2⟩).2.2.2.2

/-- "For all times of an interval" is an event up to null sets. -/
theorem null_forall_times {μ : Measure CornerPath} [SFinite μ] {S : Set (CornerPath × ℝ≥0)} (hS : MeasurableSet S)
    (z : ℝ × ℝ) : NullMeasurableSet {v : CornerPath | ∀ t, (v, t) ∈ S → dist z (v.2.val t) < ε} μ := by
  have h1 : MeasurableSet (S ∩ {q : CornerPath × ℝ≥0 | ε ≤ dist z (q.1.2.val q.2)}) :=
    hS.inter (measurableSet_le measurable_const (measurable_const.dist P145.measurable_path_joint))
  have h2 := (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ h1).compl
  convert h2 using 1
  ext v
  simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_exists, not_and, not_le]

theorem null_finiteNear {μ : Measure CornerPath} [SFinite μ] (M : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    NullMeasurableSet {v | FiniteNear ε dt p M c n v} μ := by
  have mt := measurable_tau c
  have mp : Measurable fun v : CornerPath => v.1 := measurable_fst
  have mper : Measurable fun v : CornerPath => perimeter v (TopologicalSpace.denseSeq ℝ≥0 n) := by
    have := P145.measurable_path_joint.comp (measurable_id.prodMk (measurable_const (a := TopologicalSpace.denseSeq ℝ≥0 n)))
    exact this.fst.add this.snd
  have allN {P : ℕ → CornerPath → Prop} (h : ∀ i, NullMeasurableSet {v | P i v} μ) (q : ℕ → Prop) :
      NullMeasurableSet {v | ∀ i, q i → P i v} μ := by
    have e : {v | ∀ i, q i → P i v} = ⋂ i, {v | q i → P i v} := by ext v; simp
    rw [e]
    refine NullMeasurableSet.iInter fun i => ?_
    by_cases hi : q i
    · simpa only [hi, true_imp_iff] using h i
    · simp [hi]
  unfold FiniteNear
  refine NullMeasurableSet.inter ?_ (NullMeasurableSet.inter ?_ (NullMeasurableSet.inter ?_ (NullMeasurableSet.inter ?_
    (NullMeasurableSet.inter ?_ (NullMeasurableSet.inter ?_ (MeasurableSet.const _).nullMeasurableSet)))))
  · exact ((measurableSet_lt measurable_const mp).inter ((measurableSet_lt (mp.ennreal_toReal.sub_const _)
      measurable_const).inter (measurableSet_lt mper measurable_const))).nullMeasurableSet
  · exact allN (fun i => (measurableSet_lt (mt i) (mt (i + 1))).nullMeasurableSet) _
  · exact (measurableSet_lt (mt M) measurable_const).nullMeasurableSet
  · exact allN (fun i => (measurableSet_lt (measurable_const.sub (mt i).coe_nnreal_real).abs
      measurable_const).nullMeasurableSet) _
  · refine allN (fun i => ?_) _
    have m1 : MeasurableSet {q : CornerPath × ℝ≥0 | tau c q.1 i ≤ q.2} :=
      measurableSet_le ((mt i).comp measurable_fst) measurable_snd
    have m2 : MeasurableSet {q : CornerPath × ℝ≥0 | q.2 < tau c q.1 (i + 1)} :=
      measurableSet_lt measurable_snd ((mt (i + 1)).comp measurable_fst)
    have hS : MeasurableSet {q : CornerPath × ℝ≥0 | tau c q.1 i ≤ q.2 ∧ q.2 < tau c q.1 (i + 1)} := m1.inter m2
    simpa only [mem_ofPred_eq, and_imp] using null_forall_times (ε := ε) (μ := μ) hS (p i)
  · have m1 : MeasurableSet {q : CornerPath × ℝ≥0 | tau c q.1 M ≤ q.2} :=
      measurableSet_le ((mt M).comp measurable_fst) measurable_snd
    have m2 : MeasurableSet {q : CornerPath × ℝ≥0 | q.2 ≤ TopologicalSpace.denseSeq ℝ≥0 n} :=
      measurableSet_le measurable_snd measurable_const
    have hS : MeasurableSet {q : CornerPath × ℝ≥0 | tau c q.1 M ≤ q.2 ∧ q.2 ≤ TopologicalSpace.denseSeq ℝ≥0 n} :=
      m1.inter m2
    have h := null_forall_times (ε := ε) (μ := μ) hS (p M)
    simp only [mem_ofPred_eq, and_imp] at h
    exact h

theorem null_stepNear {μ : Measure CornerPath} [SFinite μ] (hε : 0 < ε) (hd : 0 < dt) :
    NullMeasurableSet {v | StepNear ε dt p v} μ := by
  have e : {v | StepNear ε dt p v} = ⋃ (M : ℕ) (c : ℕ →₀ ℕ) (n : ℕ), {v | FiniteNear ε dt p M c n v} := by
    ext v
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨finite_of_stepNear hd, fun ⟨M, c, n, h⟩ => stepNear_of_finite hε hd h⟩
  rw [e]
  exact NullMeasurableSet.iUnion fun M => NullMeasurableSet.iUnion fun c => NullMeasurableSet.iUnion fun n =>
    null_finiteNear M c n

end

theorem step_form (d : ℝ≥0) (x : ℕ → EuclideanSpace ℝ (Fin 2)) : ∃ (dt : ℝ≥0) (p : ℕ → ℝ × ℝ), 0 < dt ∧
    ∀ t, S08.vectorEval (GMCTilings.stepPath d x) t = p ⌊t / dt⌋₊ := by
  unfold GMCTilings.stepPath
  split_ifs with h
  · exact ⟨d, fun n => (x n 0, x n 1), h, fun t => rfl⟩
  · exact ⟨1, fun _ => (x 0 0, x 0 1), one_pos, fun t => rfl⟩

/-- **Nearness of the paths is an event** up to null sets, for every random path. -/
theorem null_pathNear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {V : Ω → CornerPath}
    (hV : Measurable V) {ε : ℝ} (hε : 0 < ε) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) :
    NullMeasurableSet {ω | PathNear ε k b w (V ω)} μ := by
  obtain ⟨dt, p, hd, hp⟩ : ∃ (dt : ℝ≥0) (p : ℕ → ℝ × ℝ), 0 < dt ∧
    ∀ t, S08.vectorEval (S08.sequencePath k b (asSequence w)) t = p ⌊t / dt⌋₊ := step_form _ _
  have h := null_stepNear (μ := μ.map V) (p := p) hε hd
  have h2 := h.preimage (f := V) ⟨hV, Measure.AbsolutelyContinuous.rfl⟩
  convert h2 using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, PathNear, StepNear, hp]

end CriticalFK.P484
