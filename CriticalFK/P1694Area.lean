import CriticalFK.P1694Site
import CriticalFK.P1160Hole

/-! P1694: the area of the entry of a terminal is the sum over the children which are cut off after the stop. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

/-! One finite map: volumes along a route. -/

abbrev vol {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : ℕ := S03.diskVolume D.filling.2

theorem vol_split {n : ℕ+} {M : ST1.Decorated n} {Z C E : EmbeddedDisk M} (hZ : P872.Exact Z) (hC : P872.Exact C) (hE : P872.Exact E)
    (iZ : Function.Injective Z.dart) (iC : Function.Injective C.dart) (iE : Function.Injective E.dart)
    (h1 : range C.dart ⊆ range Z.dart) (h2 : range E.dart ⊆ range Z.dart) (h3 : Disjoint (range C.dart) (range E.dart)) :
    vol E + vol C ≤ vol Z := by
  have card : ∀ {D : EmbeddedDisk M}, P872.Exact D → Function.Injective D.dart → {t : ST1.Flag n | Sum.inl t ∈ range D.dart}.ncard = 2 * vol D :=
    fun h i => (Nat.card_coe_set_eq _).symm.trans (P1158.crosses_card h.2.1 i)
  have h4 : ({t : ST1.Flag n | Sum.inl t ∈ range E.dart} ∪ {t | Sum.inl t ∈ range C.dart}).ncard ≤ {t : ST1.Flag n | Sum.inl t ∈ range Z.dart}.ncard :=
    ncard_le_ncard (union_subset (fun _ h => h2 h) fun _ h => h1 h) (toFinite _)
  have h5 : Disjoint {t : ST1.Flag n | Sum.inl t ∈ range E.dart} {t | Sum.inl t ∈ range C.dart} := disjoint_left.2 fun _ h h' => disjoint_left.1 h3 h' h
  rw [ncard_union_eq h5 (toFinite _) (toFinite _), card hZ iZ, card hC iC, card hE iE] at h4
  omega

/-- Volume of the state number i, volume of the disk which step i cuts off. -/
def vs (x : PalmSample) (e : S12.Address) (i : ℕ) : ℕ := ((mosaicState x e i).map fun z => vol z.disk).getD 0
def gs (x : PalmSample) (e : S12.Address) (i : ℕ) : ℕ := (((mosaicTrace x e)[i]?).map fun a => vol a.child).getD 0

section
variable {x : PalmSample} {e : S12.Address} {ca : FanCaller (ST1.representative x.2.1.1.1)}

theorem state_inj (hc : mosaicCaller x e = some ca) (hi : Function.Injective ca.disk.dart) {i : ℕ} {z} (hz : mosaicState x e i = some z) :
    Function.Injective z.disk.dart := by
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz
  unfold P874.stateAt at hz
  split_ifs at hz with h0
  · cases hz; exact hi
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact (P505.callerTrace_injective _ _ (List.mem_of_getElem? ha)).2

theorem vs_step (hc : mosaicCaller x e = some ca) (hi : Function.Injective ca.disk.dart) (i : ℕ) : vs x e (i + 1) + gs x e i ≤ vs x e i := by
  cases ha : (mosaicTrace x e)[i]? with
  | none =>
    have h1 : mosaicState x e (i + 1) = none := by rw [P874.requestState_eq hc]; simp [P874.stateAt, ha]
    simp [vs, gs, ha, h1]
  | some a =>
    obtain ⟨z, hz, hev, hx, hs, hz'⟩ := P872.step_data hc ha
    have ha' := ha
    rw [P874.requestTrace_eq hc] at ha'
    obtain ⟨i1, i2⟩ := P505.callerTrace_injective _ _ (List.mem_of_getElem? ha')
    obtain ⟨x1, x2⟩ := P872.exact_event hx hev
    simp only [vs, gs, ha, hz, hz', Option.map_some, Option.getD_some]
    exact vol_split hx x1 x2 (state_inj hc hi hz) i1 i2 hs.child hs.after hs.disj

theorem vs_sum (hc : mosaicCaller x e = some ca) (hi : Function.Injective ca.disk.dart) (l N : ℕ) :
    vs x e (l + N) + ∑ i ∈ Finset.range N, gs x e (l + i) ≤ vs x e l := by
  induction N with
  | zero => simp
  | succ N ih =>
    have := vs_step hc hi (l + N)
    rw [Finset.sum_range_succ, ← add_assoc l N 1]
    omega

/-- Disks cut off after step l lie in the state l; the others lie outside. -/
theorem vs_later (hc : mosaicCaller x e = some ca) (hi : Function.Injective ca.disk.dart) {l : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, l ≤ i) :
    ∑ i ∈ S, gs x e i ≤ vs x e l := by
  have h1 : S ⊆ (Finset.range (S.sup id + 1)).image (l + ·) := fun i h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    exact Finset.mem_image.2 ⟨i - l, Finset.mem_range.2 (by omega), by have := hS i h; omega⟩
  refine (Finset.sum_le_sum_of_subset h1).trans ?_
  rw [Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
  exact (Nat.le_add_left _ _).trans (vs_sum hc hi l _)

theorem vs_earlier (hc : mosaicCaller x e = some ca) (hi : Function.Injective ca.disk.dart) {l : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, i < l) :
    vs x e l + ∑ i ∈ S, gs x e i ≤ vs x e 0 := by
  have h1 := vs_sum hc hi 0 l
  have h2 : ∑ i ∈ S, gs x e i ≤ ∑ i ∈ Finset.range l, gs x e (0 + i) := by
    simp only [zero_add]
    exact Finset.sum_le_sum_of_subset fun i h => Finset.mem_range.2 (hS i h)
  rw [zero_add] at h1
  omega
end

/-! Limits. -/

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- Volume in the unit of the areas. -/
def ar (P : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (pairAreaUnit P * (n : ℝ))

theorem unit_nonneg (P : ℝ) : 0 ≤ pairAreaUnit P := by unfold pairAreaUnit; positivity

theorem ar_mono (P : ℝ) {n k : ℕ} (h : n ≤ k) : ar P n ≤ ar P k :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) (unit_nonneg P))

theorem ar_add (P : ℝ) (n k : ℕ) : ar P (n + k) = ar P n + ar P k := by
  unfold ar
  rw [Nat.cast_add, mul_add, ENNReal.ofReal_add] <;> exact mul_nonneg (unit_nonneg P) (Nat.cast_nonneg _)

theorem ar_sum {A : Type*} (P : ℝ) (F : Finset A) (f : A → ℕ) : ar P (∑ k ∈ F, f k) = ∑ k ∈ F, ar P (f k) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ar]
  | insert k F h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ar_add, ih]

theorem area_continuous : Continuous P594.nodeArea := by
  refine Continuous.sumElim continuous_const ?_
  fun_prop

/-- The step of a child, with its volume. -/
theorem kid_volume (K : Ctx c P x m t C i e s a v) {k : ℕ} {I : ℕ → ℕ} (hI : Cuts x a k I) :
    Tendsto (fun j => ar (P j) (gs (x j) e (I j))) V (𝓝 (P594.nodeArea (t (P873.child a k)))) := by
  refine (((area_continuous.tendsto _).comp (K.run.seq.node (P873.child a k))).mono_left V_le).congr' ?_
  filter_upwards [along hI, along K.spot] with j ⟨ev, d, q1, q2, q3⟩ hj
  have q1' : (mosaicTrace (x j) e)[I j]? = some ev := by rw [P1374.trace_same hj]; exact q1
  simp only [Function.comp, finitePrimary, q3, gs, q1', Option.map_some, Option.getD_some]
  change ENNReal.ofReal (pairAreaUnit (P j) * (S03.diskVolume (detachedCaller (x j).2.1 d ev).disk.filling.2 : ℝ)) = _
  rw [P505.detachedCaller_disk]; rfl

/-- Different children are cut off at different steps. -/
theorem steps_ne (K : Ctx c P x m t C i e s a v) {k k' : ℕ} (hk : k ≠ k') {I I' : ℕ → ℕ} (hI : Cuts x a k I) (hI' : Cuts x a k' I') :
    ∀ᶠ j in (V : Filter ℕ), I j ≠ I' j := by
  obtain ⟨H, g, hF⟩ := K.run.base
  by_contra h
  rw [Ultrafilter.eventually_not.not_left] at h
  refine (perims_anti g hF K.run.fine a).injective.ne hk ?_
  refine tendsto_nhds_unique_of_eventuallyEq ((perim_lim g K.run.fine (P873.child a k)).mono_left V_le) ((perim_lim g K.run.fine (P873.child a k')).mono_left V_le) ?_
  filter_upwards [h, along hI, along hI'] with j h ⟨ev, d, q1, q2, q3⟩ ⟨ev', d', q1', q2', q3'⟩
  rw [h] at q1
  cases q1.symm.trans q1'
  cases q2.symm.trans q2'
  unfold P594.diskPerimeter
  rw [q3, q3']

/-- **`Gap2`.** -/
theorem area (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) :
    P594.nodeArea (.inr w) = ∑' k, if After c P x m e s a k then P594.nodeArea (t (P873.child a k)) else 0 := by
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  obtain ⟨ca, z, hs, hl⟩ := K.nodes
  have cuts : ∀ k, ∃ I, Cuts x a k I := fun k => by obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF K.ctx.node k; exact ⟨I, hI⟩
  choose I hI using cuts
  -- volumes of the entry and of the caller
  have e1 : ∀ᶠ j in (V : Filter ℕ), mosaicCaller (x j) e = some (ca j) ∧ Function.Injective (ca j).disk.dart ∧ vs (x j) e (stp c P x m e s j) = vol (z j).disk ∧
      vs (x j) e 0 = vol (ca j).disk := by
    filter_upwards [hs, along K.ctx.spot] with j q1 q2
    refine ⟨q1.1, P505.finiteCaller_injective _ _ (q2.symm.trans q1.1), ?_, by rw [vs, P874.requestState_zero q1.1]; rfl⟩
    have h1 : mosaicState (x j) e (stp c P x m e s j) = some (z j) := by
      rw [P874.requestState_eq q1.1, P874.requestTrace_eq q1.1]; exact q1.2.1
    rw [vs, h1]; rfl
  have l1 : Tendsto (fun j => ar (P j) (vol (z j).disk)) V (𝓝 (P594.nodeArea (.inr w))) := by
    refine ((area_continuous.tendsto _).comp ((continuous_inr.tendsto w).comp (hl w hw))).congr fun j => ?_
    change ENNReal.ofReal (pairAreaUnit (P j) * (S03.diskVolume (z j).pointedDisk.filling.2 : ℝ)) = _
    rw [show S03.diskVolume (z j).pointedDisk.filling.2 = vol (z j).disk from P1579.reroot_volume _ _]; rfl
  have l2 : Tendsto (fun j => ar (P j) (vol (ca j).disk)) V (𝓝 (P594.nodeArea (t a))) := by
    refine (((area_continuous.tendsto _).comp (K.ctx.run.seq.node a)).mono_left V_le).congr' ?_
    filter_upwards [hs, along K.ctx.spot] with j q1 q2
    simp only [Function.comp, finitePrimary, q2.symm.trans q1.1]; rfl
  have steps : ∀ F : Finset ℕ, ∀ᶠ j in (V : Filter ℕ), InjOn (fun k => I k j) F := fun F => by
    have h1 : ∀ᶠ j in (V : Filter ℕ), ∀ k ∈ F, ∀ k' ∈ F, k ≠ k' → I k j ≠ I k' j :=
      (Filter.eventually_all_finset F).2 fun k _ => (Filter.eventually_all_finset F).2 fun k' _ => by
        by_cases h : k = k'
        · exact .of_forall fun _ h' => absurd h h'
        · exact (steps_ne K.ctx h (hI k) (hI k')).mono fun _ h _ => h
    filter_upwards [h1] with j h k hk k' hk' he
    by_contra hne
    exact h k hk k' hk' hne he
  set A := After c P x m e s a
  have sumlim : ∀ F : Finset ℕ, Tendsto (fun j => ar (P j) (∑ k ∈ F, gs (x j) e (I k j))) V (𝓝 (∑ k ∈ F, P594.nodeArea (t (P873.child a k)))) := fun F => by
    simp only [ar_sum]
    exact tendsto_finsetSum _ fun k _ => kid_volume K.ctx (hI k)
  have later : ∀ F : Finset ℕ, (∀ k ∈ F, A k) → ∑ k ∈ F, P594.nodeArea (t (P873.child a k)) ≤ P594.nodeArea (.inr w) := by
    intro F hF
    refine le_of_tendsto_of_tendsto (sumlim F) l1 ?_
    filter_upwards [e1, steps F, (Filter.eventually_all_finset F).2 fun k hk => hF k hk (I k) (hI k)] with j ⟨q1, q2, q3, _⟩ q4 q5
    refine ar_mono _ ?_
    rw [← Finset.sum_image (g := fun k => I k j) (f := gs (x j) e) q4, ← q3]
    exact vs_later q1 q2 fun i hi => by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi; exact q5 k hk
  have earlier : ∀ F : Finset ℕ, (∀ k ∈ F, ¬ A k) → P594.nodeArea (.inr w) + ∑ k ∈ F, P594.nodeArea (t (P873.child a k)) ≤ P594.nodeArea (t a) := by
    intro F hF
    refine le_of_tendsto_of_tendsto (l1.add (sumlim F)) l2 ?_
    have h1 : ∀ k ∈ F, ∀ᶠ j in (V : Filter ℕ), I k j < stp c P x m e s j := fun k hk =>
      ((after_or K.ctx k (hI k)).resolve_left fun h => hF k hk h.1).2
    filter_upwards [e1, steps F, (Filter.eventually_all_finset F).2 h1] with j ⟨q1, q2, q3, q6⟩ q4 q5
    rw [← ar_add]
    refine ar_mono _ ?_
    rw [← Finset.sum_image (g := fun k => I k j) (f := gs (x j) e) q4, ← q3, ← q6]
    exact vs_earlier q1 q2 fun i hi => by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi; exact q5 k hk
  -- sums
  have total : (∑' k, if A k then P594.nodeArea (t (P873.child a k)) else 0) + (∑' k, if A k then 0 else P594.nodeArea (t (P873.child a k))) =
      P594.nodeArea (t a) := by
    rw [← ENNReal.tsum_add, ← K.ctx.run.fine.extra.sum a]
    refine tsum_congr fun k => ?_
    rw [show childAddress a k = P873.child a k from rfl]
    by_cases h : A k <;> simp [h]
  have top : P594.nodeArea (t a) ≠ ⊤ := by rw [K.ctx.node]; exact K.ctx.good.area_top
  have s1 : (∑' k, if A k then P594.nodeArea (t (P873.child a k)) else 0) ≤ P594.nodeArea (.inr w) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [← Finset.sum_filter]
    exact later _ fun k hk => (Finset.mem_filter.1 hk).2
  have s2 : P594.nodeArea (.inr w) + (∑' k, if A k then 0 else P594.nodeArea (t (P873.child a k))) ≤ P594.nodeArea (t a) := by
    rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup]
    refine iSup_le fun F => ?_
    have e : (∑ k ∈ F, if A k then 0 else P594.nodeArea (t (P873.child a k))) = ∑ k ∈ F.filter fun k => ¬ A k, P594.nodeArea (t (P873.child a k)) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ => by by_cases h : A k <;> simp [h]
    rw [e]
    exact earlier _ fun k hk => (Finset.mem_filter.1 hk).2
  refine le_antisymm ?_ s1
  rw [← total] at s2
  exact ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top top (total ▸ le_add_self)) s2

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.area
