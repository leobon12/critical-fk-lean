import CriticalFK.P1880Out

/-! P1880: the step from the root of an entry to its children, for the clause `out`, as a closed condition. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1880
open S08 S48 I01 P656 P1153 P1291 P559 P1785 P1295
open P560 (labelAt)

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ}

theorem labelAt_continuous (a : S12.Address) (m : ℕ) : Continuous fun T : S12.PrimaryInput => labelAt T a m := by
  have hc : Continuous fun v : Unit ⊕ S12.PrimaryNode => (v.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 m).elim (fun _ => 1) id : ℝ) :=
    continuous_const.sumElim ((continuous_const.sumElim continuous_id).comp (by fun_prop))
  exact hc.comp (continuous_apply a)

/-- The child is absent, or has a source, or is small, or the label is outside of it; or the label is on the rim of the root and not
near its end. -/
def OutC (c : FiniteChartCode) (b : Fin c.blocks) (i k m : ℕ) (η : ℝ) (n : ℕ) : Set (BlockJoint c) :=
  {y | (y.2.2.2.1 (some b) i).1 = true} ∪ ({y | continuation c b i y [k] = .inl ()} ∪
    ({y | 1 / ((n : ℝ) + 1) ≤ I01.nodeSource (continuation c b i y [k])} ∪ ({y | nodePerim (continuation c b i y [k]) ≤ η} ∪
      ({y | labelAt (continuation c b i y) [k] m = 1} ∪
        {y | 1 / ((n : ℝ) + 1) ≤ (1 - labelAt (continuation c b i y) [] m) * nodePerim (continuation c b i y [])}))))

theorem cont_continuous : Continuous fun y : BlockJoint c => continuation c b i y :=
  continuous_pi fun a => continuous_cont (c := c) (b := b) (i := i) (a := a)

theorem isClosed_outC (k m : ℕ) (η : ℝ) (n : ℕ) : IsClosed (OutC c b i k m η n) := by
  refine fresh_closed.union ((absent_closed _).union (IsClosed.union ?_ (IsClosed.union ?_ (IsClosed.union ?_ ?_))))
  · exact isClosed_le continuous_const (P1786.continuous_nodeSource.comp continuous_cont)
  · exact isClosed_le (continuous_nodePerim.comp continuous_cont) continuous_const
  · exact isClosed_eq ((labelAt_continuous _ _).comp cont_continuous) continuous_const
  · exact isClosed_le continuous_const ((continuous_const.sub ((labelAt_continuous _ _).comp cont_continuous)).mul
      (continuous_nodePerim.comp continuous_cont))

theorem outC_mono (k m : ℕ) (η : ℝ) : Monotone (OutC c b i k m η) := by
  intro n n' h y hy
  have h1 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    gcongr
  rcases hy with h2 | h2 | h2 | h2 | h2 | h2
  · exact .inl h2
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl (h1.trans h2)))
  · exact .inr (.inr (.inr (.inl h2)))
  · exact .inr (.inr (.inr (.inr (.inl h2))))
  · exact .inr (.inr (.inr (.inr (.inr (h1.trans h2)))))

theorem label_caller {k : ℕ} {x : FiniteSample k} {d d' : FanCaller (ST1.representative x.1.1)} {a : S12.Address} {P U : ℝ}
    (hd : descendCaller x d a = some d') {m t : ℕ} (ht : d'.targetAt x m = some t) :
    labelAt (callerTree x d P U) a m = (d'.disk.boundary.idxOf t : ℝ) / d'.disk.filling.1 := by
  simp only [labelAt, callerTree, hd, callerNode, ht, Sum.elim_inr, id]

/-- The arithmetic of the last case. -/
theorem edge_bound {P δ η l0 l1 i0 i1 i1' i0' X0 X1 : ℝ} (hP : 0 < P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (h2 : 2 / P ≤ δ * η / 4)
    (h0 : 0 < l0) (hi0 : 0 ≤ i0) (hi0' : i0' ≤ l0) (he : i0' - i0 = i1' - i1) (h1 : i1 + δ * l1 ≤ i1')
    (hX0 : |l0 / P - X0| ≤ 2 / P) (hX1 : |l1 / P - X1| ≤ 2 / P) (hb : η < X1) : δ * η / 4 ≤ (1 - i0 / l0) * X0 := by
  have a0 := abs_le.1 hX0
  have a1 := abs_le.1 hX1
  have e1 : δ * η / 4 ≤ η / 4 := by nlinarith
  have e2 : 3 * η / 4 ≤ l1 / P := by linarith [a1.1]
  have e3 : δ * l1 ≤ l0 - i0 := by linarith
  have e4 : 0 < l1 := by
    by_contra h
    have : l1 / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hP.le
    linarith
  have hs0 : 0 ≤ 1 - i0 / l0 := by
    rw [sub_nonneg, div_le_one h0]
    have : 0 < δ * l1 := by positivity
    linarith
  have hs1 : 1 - i0 / l0 ≤ 1 := by have : 0 ≤ i0 / l0 := by positivity
                                   linarith
  have e5 : (1 - i0 / l0) * (l0 / P) = (l0 - i0) / P := by field_simp
  have e6 : δ * (l1 / P) ≤ (l0 - i0) / P := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right e3 hP.le
  have e7 : δ * (3 * η / 4) ≤ δ * (l1 / P) := mul_le_mul_of_nonneg_left e2 hδ.le
  have e8 : (1 - i0 / l0) * (l0 / P - 2 / P) ≤ (1 - i0 / l0) * X0 := mul_le_mul_of_nonneg_left (by linarith [a0.2]) hs0
  have e9 : (1 - i0 / l0) * (2 / P) ≤ 1 * (2 / P) := mul_le_mul_of_nonneg_right hs1 (by positivity)
  rw [mul_sub, e5] at e8
  nlinarith

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

theorem finite_out {z : Ω × MosaicMarks} (H : Fine p c z) (ht : P1159.TreeGood (p.limit z.1).tree)
    (hL : ∀ a v, (p.limit z.1).tree a = .inr v → v.2.2.2.1 = 0 → Lab v)
    (hSd : ∀ a, ∃ r : ℕ, ∀ᶠ j in atTop, P560.SeedGap (p.finite j z.1) a (1 / ((r : ℝ) + 1))) (k : ℕ)
    (hS : ∃ E : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
        cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i = some d → H21.Same E (p.finite j z.1) [k] d) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n, ∀ᶠ j in atTop, finiteJointAt p F c j z ∈ OutC c b i k m η n := by
  obtain ⟨n0, h0⟩ := entries_fair (b := b) (i := i) (a := []) H ht (fun h => absurd rfl h) (show 0 < η / 4 by positivity)
  obtain ⟨E, hE⟩ := hS
  have inv : ∀ {n n' : ℕ}, n ≤ n' → 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := fun {n n'} h => by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    gcongr
  obtain ⟨n1, h1⟩ := common_nat (ι := E) (Q := fun e n j => ∀ d, finiteCaller (p.finite j z.1) e = some d → 0 < d.disk.filling.1 ∧
      (d.fresh = true → 1 / ((n : ℝ) + 1) ≤ sourceSeed (p.finite j z.1).2.1.2 d.disk.key) ∧
      (d.fresh = false → Flank (p.finite j z.1).2.1 d m (1 / ((n : ℝ) + 1))))
    (fun r n n' j h1 h2 d hd => ⟨(h2 d hd).1, fun h => (inv h1).trans ((h2 d hd).2.1 h), fun h => by
      obtain ⟨a1, t, a2, a3⟩ := (h2 d hd).2.2 h
      refine ⟨a1, t, a2, a3.imp_right fun ⟨m', t', b1, b2, b3, b4⟩ => ⟨m', t', b1, b2, b3, le_trans ?_ b4⟩⟩
      have := mul_le_mul_of_nonneg_right (inv h1) (Nat.cast_nonneg (α := ℝ) d.disk.filling.1)
      linarith⟩)
    (fun e => by
      obtain ⟨r, hr⟩ := hSd e
      obtain ⟨n, hn⟩ := flank_ev H.typ hL e m
      refine ⟨max r n, ?_⟩
      filter_upwards [hr, hn] with j hr hn d hd
      refine ⟨(hn d hd).1, fun h => (inv (le_max_left _ _)).trans (hr d hd h), fun h => ?_⟩
      obtain ⟨a1, t, a2, a3⟩ := (hn d hd).2 h
      refine ⟨a1, t, a2, a3.imp_right fun ⟨m', t', b1, b2, b3, b4⟩ => ⟨m', t', b1, b2, b3, le_trans ?_ b4⟩⟩
      have := mul_le_mul_of_nonneg_right (inv (le_max_right r n)) (Nat.cast_nonneg (α := ℝ) d.disk.filling.1)
      linarith)
  set δ : ℝ := 1 / ((n1 : ℝ) + 1) with hδd
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδd, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n1]
  obtain ⟨n2, hn2⟩ := exists_nat_one_div_lt (show 0 < δ * η / 4 by positivity)
  refine ⟨max n1 n2, ?_⟩
  have hsc := H.good.scale
  have e1 : ∀ᶠ j in atTop, 2 / p.scale j ≤ δ * η / 4 :=
    (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsc).eventually_lt_const (by positivity)).mono fun _ h => h.le
  filter_upwards [h0, hE, h1, e1, hsc.eventually_gt_atTop 1, H.real] with j h0 hE h1 e1 hP hr
  have hP0 : 0 < p.scale j := by linarith
  have e2 : δ * η / 4 ≤ η / 4 := by nlinarith
  cases hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 with
  | true => exact .inl hmode
  | false =>
    right
    obtain ⟨d, hd, hf⟩ := mode_entry p F c b j i z hmode
    have hd' : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d := hd
    have hI := entry_inherited (H.bit j) hr hd' hf
    have h2 : continuation c b i (finiteJointAt p F c j z) =
        callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
      have := finite_continuation p F c b j i z
      rw [hd] at this; exact this
    cases h3 : descendCaller (p.finite j z.1).2.1 d [k] with
    | none => left; change continuation c b i _ _ = _; rw [h2]; simp only [callerTree, h3]
    | some d1 =>
      right
      obtain ⟨e, he, -, h4⟩ := hE d hd d1 h3
      obtain ⟨f1, f2, f3⟩ := h1 ⟨e, he⟩ d1 h4
      have n1' : continuation c b i (finiteJointAt p F c j z) [k] =
          .inr (callerNode (p.finite j z.1).2.1 d1 (Encodable.encode [k]) (p.scale j) (pairAreaUnit (p.scale j))) := by
        rw [h2]; simp only [callerTree, h3]
      cases hf1 : d1.fresh with
      | true =>
        left
        change _ ≤ I01.nodeSource _
        rw [n1']
        change _ ≤ (if d1.fresh = true ∧ 0 < d1.disk.filling.1 then sourceSeed (p.finite j z.1).2.1.2 d1.disk.key else 0)
        rw [ite_eq_left ⟨hf1, f1⟩]
        exact (inv (le_max_left _ _)).trans (f2 hf1)
      | false =>
        right
        by_cases hbig : nodePerim (continuation c b i (finiteJointAt p F c j z) [k]) ≤ η
        · exact .inl hbig
        right
        have hbig := not_le.1 hbig
        rw [n1'] at hbig
        obtain ⟨hC, t, t1, t2⟩ := f3 hf1
        have hl1 : labelAt (continuation c b i (finiteJointAt p F c j z)) [k] m = (d1.disk.boundary.idxOf t : ℝ) / d1.disk.filling.1 := by
          rw [h2]; exact label_caller h3 t1
        rcases t2 with t2 | ⟨m', t', t2, t3, t4, t5⟩
        · left
          change labelAt _ _ _ = 1
          rw [hl1, t2, div_self (by exact_mod_cast f1.ne')]
        right
        change _ ≤ (1 - labelAt _ _ _) * nodePerim _
        have hk : (callerChildren (p.finite j z.1).2.1 d)[k]? = some d1 := by
          rw [← P910.descend_snoc (a := []) _ rfl]; exact h3
        have hmem := List.mem_of_getElem? hk
        rw [callerChildren, List.mem_mergeSort] at hmem
        rcases List.mem_append.1 hmem with hmem | hmem
        · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hmem
          obtain ⟨g1, g2, g3⟩ := child_pair hI.good.1 hI.good.2 hI.source hev hf1 hC t1 t2 t3 t4
          have hl0 : labelAt (continuation c b i (finiteJointAt p F c j z)) [] m = (d.disk.boundary.idxOf t : ℝ) / d.disk.filling.1 := by
            rw [h2]; exact label_caller rfl g1
          have n0' : continuation c b i (finiteJointAt p F c j z) [] =
              .inr (callerNode (p.finite j z.1).2.1 d (Encodable.encode ([] : List ℕ)) (p.scale j) (pairAreaUnit (p.scale j))) := by
            rw [h2]; rfl
          have hp0 : d.disk.boundary.idxOf t' < d.disk.filling.1 := P661.idx_in _ g2
          have hp0' : (d.disk.boundary.idxOf t' : ℝ) ≤ d.disk.filling.1 := by exact_mod_cast hp0.le
          rw [hl0, n0']
          refine le_trans ((inv (le_max_right _ _)).trans hn2.le) (edge_bound hP0 hδ hδ1 hη e1 (by exact_mod_cast (Nat.zero_le _).trans_lt hp0)
            (Nat.cast_nonneg _) hp0' ?_ t5 (perim_near d _ hP _) (perim_near _ _ hP _) hbig)
          exact_mod_cast g3
        · exfalso
          have hT := Option.mem_toList.1 hmem
          obtain ⟨u, hu⟩ : ∃ u, d.target (p.finite j z.1).2.1 = some u := by
            cases hu : d.target (p.finite j z.1).2.1 with
            | none => simp [terminalCaller, hu] at hT
            | some u => exact ⟨u, rfl⟩
          have h5 := (h0 d hd' hf d rfl u hu hP).1.rest hT
          have h6 := (abs_le.1 (perim_near d1 (Encodable.encode [k]) hP (pairAreaUnit (p.scale j)))).1
          have h7 : (d1.disk.filling.1 : ℝ) / p.scale j ≤ 2 * (η / 4) + 2 / p.scale j := by
            rw [div_le_iff₀ hP0, add_mul, div_mul_cancel₀ _ hP0.ne']; linarith
          linarith

/-- **From the root of the entry to its children.** -/
theorem root_out (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsBlockExtraction p F L)
    (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) : ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false →
      ∀ k v, continuation c b i x [k] = .inr v → v.2.2.2.1 = 0 → ∀ m, labelAt (continuation c b i x) [] m = 1 →
        labelAt (continuation c b i x) [k] m = 1 := by
  have hg : ∀ᵐ ω ∂p.law, P1159.TreeGood (p.limit ω).tree := P1470.good_ae (κ := .free) h1 h3 hp.1
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have up : ∀ {q : Ω → Prop} {bound}, (∀ᵐ ω ∂p.law, q ω) → ∀ᵐ z ∂limitChartMeasure p c bound, q z.1 :=
    fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hall : ∀ k m r : ℕ, ∀ᵐ x ∂jointEnvelope p L c, ∃ n, x ∈ OutC c b i k m (1 / ((r : ℝ) + 1)) n :=
    fun k m r => joint_limit hp hc (isClosed_outC k m _) (outC_mono k m _) fun bound => by
      filter_upwards [fine_ae h1 h3 hp.1 c bound, H21.same_ae h1 h3 hp.1 c bound, up hg, up (lab_ae h1 h3 hp.1),
        up (P1469.seeds_ae (κ := .free) h1 h3 hp.1)] with z H hS ht hL hSd
      exact finite_out H ht hL hSd k (hS (some b) i [k] (by simp)) m (by positivity)
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun m => ae_all_iff.2 (hall k m), P1562.absent_or_pos h1 h3 hp c hc b]
    with x hx hpos hmode k v hv hs m hm
  have hX : 0 < nodePerim (continuation c b i x [k]) := by
    have := hpos i [k] (by simp)
    exact this.resolve_left (by rw [hv]; simp)
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hX
  obtain ⟨n, hn⟩ := hx k m r
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rcases hn with h | h | h | h | h | h
  · exact absurd (h.symm.trans hmode) (by simp)
  · exact absurd (h.symm.trans hv) (by simp)
  · have h : 1 / ((n : ℝ) + 1) ≤ I01.nodeSource (continuation c b i x [k]) := h
    rw [hv] at h
    have h : 1 / ((n : ℝ) + 1) ≤ v.2.2.2.1 := h
    linarith
  · exact absurd h (not_le.2 hr)
  · exact h
  · have h : 1 / ((n : ℝ) + 1) ≤ (1 - labelAt (continuation c b i x) [] m) * nodePerim (continuation c b i x []) := h
    rw [hm, sub_self, zero_mul] at h
    linarith

end CriticalFK.P1880
