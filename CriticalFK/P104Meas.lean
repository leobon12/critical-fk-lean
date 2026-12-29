import CriticalFK.P104Past
import CriticalFK.P101DiskLaw
import CriticalFK.S05DefsRunPinch

/-! P104: the terms of the factorization are measurable functions of the record. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P104
open S05

/-! ### Paths at a random time -/

section Paths
variable {T : Type*} [MeasurableSpace T] {z : T → LengthPath} {r : T → ℝ≥0}

theorem eval_countable (hz : Measurable z) (hr : Measurable r) (hc : (range r).Countable) : Measurable fun x => (z x).val (r x) := by
  intro B hB
  have e : (fun x => (z x).val (r x)) ⁻¹' B = ⋃ v ∈ range r, (r ⁻¹' {v} ∩ (fun x => (z x).val v) ⁻¹' B) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨r x, ⟨x, rfl⟩, rfl, h⟩, fun ⟨v, _, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  refine MeasurableSet.biUnion hc fun v _ => (hr (measurableSet_singleton _)).inter ?_
  exact ((measurable_pi_apply (X := fun _ : ℝ≥0 => Split) v).comp (measurable_subtype_coe.comp hz)) hB

theorem right_tendsto (z : LengthPath) {s : ℝ≥0} {t : ℕ → ℝ≥0} (h : Tendsto t atTop (𝓝 s)) (hle : ∀ n, s ≤ t n) :
    Tendsto (fun n => z.val (t n)) atTop (𝓝 (z.val s)) :=
  (continuousWithinAt_Ioi_iff_Ici.1 (z.2.isRightContinuous s)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun n => hle n⟩)

theorem measurable_eval (hz : Measurable z) (hr : Measurable r) : Measurable fun x => (z x).val (r x) := by
  refine measurable_of_tendsto_metrizable (f := fun n x => (z x).val (P114.up n (r x))) (fun n => ?_) (tendsto_pi_nhds.2 fun x => ?_)
  · exact eval_countable hz ((P114.measurable_up n).comp hr) ((P114.countable_up n).mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩))
  · exact right_tendsto _ (P114.tendsto_up _) fun n => (P114.lt_up n _).le

theorem measurable_pre (hz : Measurable z) (hr : Measurable r) : Measurable fun x => pre (z x) (r x) := by
  refine measurable_of_tendsto_metrizable (f := fun n x => (z x).val (P114.down n (r x))) (fun n => ?_) (tendsto_pi_nhds.2 fun x => ?_)
  · exact eval_countable hz ((P114.measurable_down n).comp hr) ((P114.countable_down n).mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩))
  · rcases eq_or_ne (r x) 0 with h | h
    · rw [h, P114.pre_zero]
      have : ∀ n, P114.down n 0 = 0 := fun n => by simp [P114.down]
      simp only [this]; exact tendsto_const_nhds
    · exact (P101.tendsto_pre (z x) (r x)).comp (P114.tendsto_down (pos_iff_ne_zero.2 h))

theorem measurable_jump (hz : Measurable z) (hr : Measurable r) : Measurable fun x => jump (z x) (r x) :=
  (measurable_eval hz hr).sub (measurable_pre hz hr)

theorem measurable_sideValue {u : T → Split} {i : T → Bool} (hu : Measurable u) (hi : Measurable i) :
    Measurable fun x => sideValue (u x) (i x) := by
  unfold sideValue
  exact Measurable.ite (hi (measurableSet_singleton true)) hu.snd hu.fst

theorem measurable_sideJump {p : T → ℝ≥0 × Bool} (hz : Measurable z) (hp : Measurable p) :
    Measurable fun x => sideValue (jump (z x) (p x).1) (p x).2 := measurable_sideValue (measurable_jump hz hp.fst) hp.snd

end Paths

/-! ### The payloads -/

/-- A measurable reading of the remaining disk with its target. -/
theorem measurable_read {Y : Type} [MeasurableSpace Y] (t : ℝ≥0) (y0 : Y) {f : MarkedD → Y} (hf : Measurable f) :
    Measurable fun e : E => (e.remaining t).elim y0 fun c => f (c.disk, c.target) := by
  have h1 : Measurable fun e : E => e.remaining t :=
    (measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp P114.measurable_parts))).fst
  have h2 : Measurable fun c : Component S05.D => (c.disk, c.chart, c.source, c.target, c.prime, c.boundary) := comap_measurable _
  exact (MoT.S06P1.measurable_elim y0 (hf.comp (h2.fst.prodMk h2.snd.snd.snd.fst))).comp h1

theorem post_elim (e : E) (t : ℝ≥0) (F : MarkedD → ℝ≥0∞) : postValue e t F = (e.remaining t).elim 0 fun c => F (c.disk, c.target) := by
  unfold postValue; cases e.remaining t <;> rfl

theorem measurable_post (t : ℝ≥0) {F : MarkedD → ℝ≥0∞} (hF : Measurable F) : Measurable fun e : E => postValue e t F := by
  simp only [post_elim]; exact measurable_read t 0 hF

/-- The `n`-th offspring has time and side `p`. -/
def IsCut (e : E) (p : ℝ≥0 × Bool) (n : ℕ) : Prop := ∃ c, e.offspring n = some c ∧ c.time = p.1 ∧ c.side = p.2

theorem measurableSet_isCut {p : E → ℝ≥0 × Bool} (hp : Measurable p) (n : ℕ) : MeasurableSet {e : E | IsCut e (p e) n} := by
  have h0 : Measurable fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive, c.perimeter, c.root, c.chart, c.prime, c.boundary) :=
    comap_measurable _
  have h1 : Measurable fun o : Option (PinchDisk S05.D) => o.elim (none : Option (ℝ≥0 × Bool)) fun c => some (c.time, c.side) :=
    MoT.S06P1.measurable_elim _ (MoT.measurable_some.comp (h0.snd.fst.prodMk h0.snd.snd.fst))
  have e : {e : E | IsCut e (p e) n} = {e : E | (e.offspring n).elim ((0 : ℝ≥0), false) (fun c => (c.time, c.side)) = p e} ∩
      {e : E | (e.offspring n).elim false (fun _ => true) = true} := by
    ext e
    simp only [IsCut, mem_ofPred_eq, mem_inter_iff]
    rcases e.offspring n with _ | c <;> simp [Prod.ext_iff]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun ((MoT.S06P1.measurable_elim _ (h0.snd.fst.prodMk h0.snd.snd.fst)).comp (P114.measurable_offspring n)) hp
  · exact ((MoT.S06P1.measurable_elim false measurable_const).comp (P114.measurable_offspring n)) (measurableSet_singleton true)

open Classical in
theorem cutAt_some (e : E) (p : ℝ≥0 × Bool) (h : ∃ n c, e.offspring n = some c ∧ c.time = p.1 ∧ c.side = p.2) :
    ∃ N, cutAt e p.1 p.2 = e.offspring N ∧ IsCut e p N ∧ ∀ m < N, ¬ IsCut e p m :=
  ⟨_, dite_eq_left h, Nat.find_spec h, fun _ hm => Nat.find_min h hm⟩

theorem payload_eq (e : E) (p : ℝ≥0 × Bool) (G : S05.D → ℝ≥0∞) :
    jumpPayload e p G = ∑' n, ({n | IsCut e p n ∧ ∀ m < n, ¬ IsCut e p m} : Set ℕ).indicator (fun n => (e.offspring n).elim 0 fun c => G c.disk) n := by
  by_cases h : ∃ n c, e.offspring n = some c ∧ c.time = p.1 ∧ c.side = p.2
  · obtain ⟨N, h1, h2, h3⟩ := cutAt_some e p h
    have hN : N ∈ {n | IsCut e p n ∧ ∀ m < n, ¬ IsCut e p m} := ⟨h2, h3⟩
    rw [tsum_eq_single N]
    · rw [indicator_of_mem hN]
      unfold jumpPayload; rw [h1]; cases e.offspring N <;> rfl
    · intro n hn
      refine indicator_of_notMem (fun h4 => hn ?_) _
      exact le_antisymm (not_lt.1 fun k => h4.2 _ k h2) (not_lt.1 fun k => h3 _ k h4.1)
  · have h1 : cutAt e p.1 p.2 = none := dite_eq_right h
    unfold jumpPayload; rw [h1]
    exact (ENNReal.tsum_eq_zero.2 fun n => indicator_of_notMem (fun h2 => h ⟨n, h2.1⟩) _).symm

theorem measurable_payload {p : E → ℝ≥0 × Bool} (hp : Measurable p) {G : S05.D → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun e : E => jumpPayload e (p e) G := by
  simp only [payload_eq]
  have h0 : Measurable fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive, c.perimeter, c.root, c.chart, c.prime, c.boundary) :=
    comap_measurable _
  refine Measurable.tsum fun n => ?_
  have h1 : Measurable fun e : E => (e.offspring n).elim (0 : ℝ≥0∞) fun c => G c.disk :=
    (MoT.S06P1.measurable_elim _ (hG.comp h0.fst)).comp (P114.measurable_offspring n)
  have h2 : MeasurableSet {e : E | IsCut e (p e) n ∧ ∀ m < n, ¬ IsCut e (p e) m} := by
    have : {e : E | ∀ m < n, ¬ IsCut e (p e) m} = ⋂ m, ⋂ _ : m < n, {e : E | IsCut e (p e) m}ᶜ := by ext e; simp
    refine (measurableSet_isCut hp n).inter (s₂ := {e : E | ∀ m < n, ¬ IsCut e (p e) m}) ?_
    rw [this]; exact .iInter fun m => .iInter fun _ => (measurableSet_isCut hp m).compl
  exact h1.indicator h2

theorem payload_le (e : E) (p : ℝ≥0 × Bool) {G : S05.D → ℝ≥0∞} (hG : ∀ d, G d ≤ 1) : jumpPayload e p G ≤ 1 := by
  unfold jumpPayload; split
  · exact zero_le
  · exact hG _

theorem measurable_kernel {γ : ℝ} (hγ : S04.Subcritical γ) {p : E → ℝ≥0 × Bool} (hp : Measurable p) {G : S05.D → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun e : E => jumpKernel γ e (p e) G := by
  have h1 : Measurable fun e : E => |sideValue (jump e.lengths (p e).1) (p e).2| := (measurable_sideJump P114.measurable_lengths hp).abs
  exact (Measure.measurable_lintegral hG).comp ((P101.measurable_K (Or.inl hγ)).comp h1)

theorem jkernel_le {γ : ℝ} (hγ : S04.Subcritical γ) (e : E) (p : ℝ≥0 × Bool) {G : S05.D → ℝ≥0∞} (hG : ∀ d, G d ≤ 1) : jumpKernel γ e p G ≤ 1 := by
  unfold jumpKernel
  refine (lintegral_mono hG).trans ?_
  rw [lintegral_one]; exact P101.K_le (Or.inl hγ) _

/-! ### The requirement on the selection, from the sample space to the records -/

/-- The jumps selected by `v` are jumps before `t`, and the record survives at `t`. -/
def Selected {n : ℕ} (e : E) (t : ℝ≥0) (v : Fin n → ℝ≥0 × Bool) : Prop :=
  Survives e t ∧ ∀ i, 0 < (v i).1 ∧ (v i).1 ≤ t ∧ sideValue (jump e.lengths (v i).1) (v i).2 ≠ 0

theorem selected_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E} (hX : AEMeasurable X μ) {τ : E → ℝ≥0}
    (hτ : AEMeasurable τ (μ.map X)) {n : ℕ} {v : E → Fin n → ℝ≥0 × Bool} (hv : AEMeasurable v (μ.map X)) {A : Set E}
    (hA : NullMeasurableSet A (μ.map X)) (h : ∀ᵐ p ∂μ, X p ∈ A → Selected (X p) (τ (X p)) (v (X p))) :
    ∀ᵐ e ∂μ.map X, e ∈ A → Selected e (τ e) (v e) := by
  obtain ⟨τ', h1, h2⟩ := hτ
  obtain ⟨v', h3, h4⟩ := hv
  obtain ⟨A', -, h5, h6⟩ := hA.exists_measurable_superset_ae_eq
  have h6' := Filter.eventuallyEqSet_iff.1 h6
  have hS : MeasurableSet {e : E | e ∈ A' → Selected e (τ' e) (v' e)} := by
    have a1 : MeasurableSet {e : E | Selected e (τ' e) (v' e)} := by
      have b1 : MeasurableSet {e : E | Survives e (τ' e)} := measurableSet_lt h1.coe_nnreal_ennreal P114.measurable_lifetime
      have b2 : ∀ i, Measurable fun e => v' e i := fun i => (measurable_pi_apply i).comp h3
      have b3 : {e : E | Selected e (τ' e) (v' e)} = {e : E | Survives e (τ' e)} ∩ ⋂ i, ({e | 0 < (v' e i).1} ∩ ({e | (v' e i).1 ≤ τ' e} ∩
          {e : E | sideValue (jump e.lengths (v' e i).1) (v' e i).2 = 0}ᶜ)) := by
        ext e; simp [Selected]
      rw [b3]
      exact b1.inter (.iInter fun i => (measurableSet_lt measurable_const (b2 i).fst).inter ((measurableSet_le (b2 i).fst h1).inter
        (measurableSet_eq_fun (measurable_sideJump P114.measurable_lengths (b2 i)) measurable_const).compl))
    have : {e : E | e ∈ A' → Selected e (τ' e) (v' e)} = A'ᶜ ∪ {e : E | Selected e (τ' e) (v' e)} := by ext e; simp [imp_iff_not_or]
    rw [this]; exact h5.compl.union a1
  have h7 : ∀ᵐ e ∂μ.map X, e ∈ A' → Selected e (τ' e) (v' e) := by
    refine (ae_map_iff hX hS).2 ?_
    filter_upwards [h, ae_of_ae_map hX h2, ae_of_ae_map hX h4, ae_of_ae_map hX h6'] with p a b c d hp
    rw [← b, ← c]; exact a (d.1 hp)
  filter_upwards [h7, h2, h4, h6'] with e a b c d he
  rw [b, c]; exact a (d.2 he)

end CriticalFK.P104
