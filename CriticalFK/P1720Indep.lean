import CriticalFK.P1720Cell

/-! P1720, part 7: **the raw fields are independent free fields**, given disk, target, geometry, spare disks and uniform variables. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1720
open S05 (rawCut)
open S44 (levelLaw critLaw signedSample)
open S07 (freshMarked cutIndex cutReadout)
open P475 (Data Cs)
open P650 (Smp law smp)

variable (V : Ver)

/-- What holds for almost every sample. -/
structure Ver.Ok (p : Cs) : Prop where
  num : ∀ n, num (cutIndex (cutReadout 2 p) n) = V.J n p
  data : ∀ i x, rawCut 2 p.1 p.2 i = some x → p ∈ (V.D i).V ∧ (V.D i).k p = S44.cutConst 0 x ∧
    ∀ J, (V.D i).T (J, p) = pullAdd dWin x.chart (fun _ => 0) J
  conf : ∀ i x, rawCut 2 p.1 p.2 i = some x → MoT.Conf x.chart dWin dWin

theorem Ver.ok_ae : ∀ᵐ w ∂law, V.Ok (smp w) := by
  have h : ∀ᵐ p ∂M0, V.Ok p := by
    filter_upwards [ae_all_iff.2 V.hJ, ae_all_iff.2 fun i => (V.D i).spec, ae_all_iff.2 fun i => (V.D i).chart] with p h1 h2 h3
    refine ⟨h1, fun i x hx => ⟨(h2 i).1.1 (by unfold P475.Has; rw [hx]; rfl), ?_, ((h2 i).2 x hx).2.2⟩,
      fun i x hx => by rw [h3 i x hx]; exact (V.D i).conf p⟩
    have := ((h2 i).2 x hx).1 0
    rw [this, zero_add]
  exact P475.ae_pull P650.meas_smp P650.smp_law h

/-- The cut of a used label. -/
theorem Ver.Ok.cut {p : Cs} (h : V.Ok p) {n : ℕ} (hn : V.J n p ≠ 0) : ∃ x, cutIndex (cutReadout 2 p) n = some (V.J n p - 1) ∧
    rawCut 2 p.1 p.2 (V.J n p - 1) = some x ∧ (cutReadout 2 p).exploration.offspring (V.J n p - 1) = some (S05.pinchChild 2 p.1 p.2 x) := by
  have e : cutIndex (cutReadout 2 p) n = some (V.J n p - 1) := num_succ.1 (by rw [h.num]; omega)
  obtain ⟨ch, -, h2⟩ := P475.index_child e
  obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 p.1 p.2 (V.J n p - 1)).map (S05.pinchChild 2 p.1 p.2) = some ch from h2)
  exact ⟨x, e, hx, by rw [h2, h3]⟩

/-- On a cell of the code. -/
theorem cell (hf : S44.Q13_fresh) (S : Finset ℕ) (v : ℕ → ℕ × Fin 3) {K : Set (Cs × Xt)} (mK : MeasurableSet K) {C : ℕ → Set (Fld dWin)}
    (mC : ∀ n, MeasurableSet (C n)) :
    law {w | (q0 w ∈ K ∧ ∀ n ∈ S, V.raw w n ∈ C n) ∧ ∀ n ∈ S, V.cd (smp w) n = v n} =
      law {w | q0 w ∈ K ∧ ∀ n ∈ S, V.cd (smp w) n = v n} * ∏ n ∈ S, levelLaw 0 (C n) := by
  set U := S.filter fun n => (v n).1 ≠ 0 with hU
  set W := S.filter fun n => ¬ (v n).1 ≠ 0 with hW
  by_cases inj : ∀ n ∈ U, ∀ n' ∈ U, (v n).1 - 1 = (v n').1 - 1 → n = n'
  swap
  · push Not at inj
    obtain ⟨n, hn, n', hn', e, hne⟩ := inj
    have h0 : law {w | q0 w ∈ K ∧ ∀ n ∈ S, V.cd (smp w) n = v n} = 0 := by
      refine measure_mono_null (fun w hw => ?_) (ae_iff.1 V.ok_ae)
      intro hk
      have a1 : V.J n (smp w) = (v n).1 := congrArg Prod.fst (hw.2 n (Finset.mem_filter.1 hn).1)
      have a2 : V.J n' (smp w) = (v n').1 := congrArg Prod.fst (hw.2 n' (Finset.mem_filter.1 hn').1)
      obtain ⟨-, b1, -⟩ := hk.cut V (n := n) (by rw [a1]; exact (Finset.mem_filter.1 hn).2)
      obtain ⟨-, b2, -⟩ := hk.cut V (n := n') (by rw [a2]; exact (Finset.mem_filter.1 hn').2)
      rw [a1] at b1; rw [a2, ← e] at b2
      exact hne (index_inj b1 b2)
    rw [h0, zero_mul]
    refine measure_mono_null ?_ h0
    rintro w ⟨⟨a, -⟩, b⟩
    exact ⟨a, b⟩
  -- cuts and labels
  let i : ℕ → ℕ := fun n => (v n).1 - 1
  let T := U.image i
  let g : ℕ → ℕ := fun j => if h : ∃ n ∈ U, i n = j then h.choose else 0
  have hg : ∀ n ∈ U, g (i n) = n := fun n hn => by
    have h : ∃ n' ∈ U, i n' = i n := ⟨n, hn, rfl⟩
    show (if h : ∃ n' ∈ U, i n' = i n then h.choose else 0) = n
    rw [dite_eq_left h]
    exact inj _ h.choose_spec.1 _ hn h.choose_spec.2
  let b' : ℕ → ℝ := fun j => lev (v (g j)).2
  let C' : ℕ → Set (Fld dWin) := fun j => sh (-b' j) ⁻¹' C (g j)
  have mC' : ∀ j, MeasurableSet (C' j) := fun j => meas_sh _ (mC _)
  have hprod : ∏ j ∈ T, levelLaw (b' j) (C' j) = ∏ n ∈ U, levelLaw 0 (C n) := by
    rw [Finset.prod_image fun n hn n' hn' e => inj n hn n' hn' e]
    refine Finset.prod_congr rfl fun n hn => ?_
    show levelLaw (b' (i n)) (sh (-b' (i n)) ⁻¹' C (g (i n))) = _
    rw [sh_apply _ (mC _), hg n hn]
  -- the event of the past
  have mcd : MeasurableSet {p : Cs | ∀ n ∈ S, V.cd p n = v n} := by
    have e : {p : Cs | ∀ n ∈ S, V.cd p n = v n} = ⋂ n ∈ S, {p | V.cd p n = v n} := by ext p; simp
    rw [e]; exact S.measurableSet_biInter fun n _ => V.meas_cd n (measurableSet_singleton _)
  have mE : MeasurableSet {p : Cs | ∀ j ∈ T, p ∈ (V.D j).E 0 (b' j)} := by
    have e : {p : Cs | ∀ j ∈ T, p ∈ (V.D j).E 0 (b' j)} = ⋂ j ∈ T, (V.D j).E 0 (b' j) := by ext p; simp
    rw [e]; exact T.measurableSet_biInter fun j _ => (V.D j).mE _ _
  let K1 : Set (Om × S05.Geometry) := {q | (((mo q.1, q.2), ex q.1.2) : Cs × Xt) ∈ K ∧ (mo q.1, q.2) ∈ {p : Cs | ∀ n ∈ S, V.cd p n = v n} ∧
    (mo q.1, q.2) ∈ {p : Cs | ∀ j ∈ T, p ∈ (V.D j).E 0 (b' j)} ∧ ∀ n ∈ W, (q.1.2 n).2.2 ∈ C n}
  have mp : Measurable fun q : Om × S05.Geometry => ((mo q.1, q.2) : Cs) := (meas_mo.comp measurable_fst).prodMk measurable_snd
  have mK1 : MeasurableSet K1 := by
    refine ((mp.prodMk (meas_ex.comp measurable_fst.snd)) mK).inter ((mp mcd).inter ((mp mE).inter ?_))
    have e : {q : Om × S05.Geometry | ∀ n ∈ W, (q.1.2 n).2.2 ∈ C n} = ⋂ n ∈ W, {q | (q.1.2 n).2.2 ∈ C n} := by ext p; simp
    show MeasurableSet {q : Om × S05.Geometry | ∀ n ∈ W, (q.1.2 n).2.2 ∈ C n}
    rw [e]; exact W.measurableSet_biInter fun n _ => ((measurable_pi_apply n).comp measurable_fst.snd).snd.snd (mC n)
  have J1 := joint_rect P463.Q13_transport_of hf meas_mo mo_marks mo_law V.D 0 T b' mK1 (fun q hq j hj => hq.2.2.1 j hj) mC'
  -- on one sample
  have pt : ∀ w, V.Ok (smp w) → (∀ n ∈ S, V.cd (smp w) n = v n) → (∀ j ∈ T, smp w ∈ (V.D j).E 0 (b' j)) ∧
      ((∀ n ∈ S, V.raw w n ∈ C n) ↔ (∀ n ∈ W, (w.2 n).2.2 ∈ C n) ∧ ∀ j ∈ T, (V.D j).T (w.1.2.2, smp w) ∈ C' j) := by
    intro w hk hv
    refine ⟨fun j hj => ?_, fun h => ⟨fun n hn => ?_, fun j hj => ?_⟩, fun h n hn => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
      have hn' := Finset.mem_filter.1 hn
      have a := hv n hn'.1
      have a1 : V.J n (smp w) = (v n).1 := congrArg Prod.fst a
      have a2 : (if V.J n (smp w) = 0 then (0 : Fin 3) else rd ((V.D (V.J n (smp w) - 1)).k (smp w))) = (v n).2 := congrArg Prod.snd a
      rw [a1, ite_eq_right hn'.2] at a2
      obtain ⟨x, -, b1, -⟩ := hk.cut V (n := n) (by rw [a1]; exact hn'.2)
      rw [a1] at b1
      obtain ⟨c1, c2, -⟩ := hk.data _ x b1
      refine ⟨c1, ?_⟩
      show 0 + (V.D (i n)).k (smp w) = lev (v (g (i n))).2
      rw [hg n hn, ← a2, zero_add, c2, lev_rd]
    · have hn' := Finset.mem_filter.1 hn
      have h1 := h n hn'.1
      unfold Ver.raw Ver.get at h1
      rwa [hv n hn'.1, ite_eq_left (not_not.1 hn'.2)] at h1
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
      have hn' := Finset.mem_filter.1 hn
      have h1 := h n hn'.1
      unfold Ver.raw Ver.get at h1
      rw [hv n hn'.1, ite_eq_right hn'.2] at h1
      show sh (-lev (v (g (i n))).2) _ ∈ C (g (i n))
      rw [hg n hn]; exact h1
    · unfold Ver.raw Ver.get
      rw [hv n hn]
      by_cases h0 : (v n).1 = 0
      · rw [ite_eq_left h0]; exact h.1 n (Finset.mem_filter.2 ⟨hn, not_not.2 h0⟩)
      · rw [ite_eq_right h0]
        have hu : n ∈ U := Finset.mem_filter.2 ⟨hn, h0⟩
        have h1 : sh (-lev (v (g (i n))).2) _ ∈ C (g (i n)) := h.2 (i n) (Finset.mem_image_of_mem i hu)
        rw [hg n hu] at h1; exact h1
  -- the two events on the samples
  let A1 : Set Smp := {w | q0 w ∈ K ∧ (∀ n ∈ S, V.cd (smp w) n = v n) ∧ (∀ j ∈ T, smp w ∈ (V.D j).E 0 (b' j)) ∧ ∀ n ∈ W, (w.2 n).2.2 ∈ C n}
  let A2 : Set Smp := {w | w ∈ A1 ∧ ∀ j ∈ T, (V.D j).T (w.1.2.2, smp w) ∈ C' j}
  have ms : Measurable fun w : Smp => fun n => (w.2 n).2.2 := measurable_pi_iff.2 fun n => ((measurable_pi_apply n).comp measurable_snd).snd.snd
  have mA1 : MeasurableSet A1 := (meas_q0 mK).inter ((P650.meas_smp mcd).inter ((P650.meas_smp mE).inter
    (ms (MeasurableSet.pi W.countable_toSet fun n _ => mC n))))
  have mA2 : MeasurableSet A2 := by
    have e : {w : Smp | ∀ j ∈ T, (V.D j).T (w.1.2.2, smp w) ∈ C' j} = ⋂ j ∈ T, {w | (V.D j).T (w.1.2.2, smp w) ∈ C' j} := by ext p; simp
    refine mA1.inter ?_
    show MeasurableSet {w : Smp | ∀ j ∈ T, (V.D j).T (w.1.2.2, smp w) ∈ C' j}
    rw [e]
    exact T.measurableSet_biInter fun j _ => ((V.D j).mT.comp (measurable_fst.snd.snd.prodMk P650.meas_smp)) (mC' j)
  have k1 : law {w | (q0 w ∈ K ∧ ∀ n ∈ S, V.raw w n ∈ C n) ∧ ∀ n ∈ S, V.cd (smp w) n = v n} = law A2 := by
    refine measure_congr ?_
    filter_upwards [V.ok_ae] with w hk
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b1, b2⟩ := pt w hk h.2
      have b3 := b2.1 h.1.2
      exact ⟨⟨h.1.1, h.2, b1, b3.1⟩, b3.2⟩
    · obtain ⟨⟨c1, c2, -, c4⟩, c5⟩ := h
      exact ⟨⟨c1, (pt w hk c2).2.2 ⟨c4, c5⟩⟩, c2⟩
  have k2 : law A1 = law {w | q0 w ∈ K ∧ ∀ n ∈ S, V.cd (smp w) n = v n} * ∏ n ∈ W, levelLaw 0 (C n) := by
    have mA : MeasurableSet {x : Cs × Xt | x ∈ K ∧ ∀ n ∈ S, V.cd x.1 n = v n} := mK.inter (measurable_fst mcd)
    refine Eq.trans (measure_congr ?_) (spare_ind mA W mC)
    filter_upwards [V.ok_ae] with w hk
    refine propext ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, (pt w hk h.1.2).1, h.2⟩⟩
  have k3 := put_law.measure_preimage mA1.nullMeasurableSet
  have k4 := put_law.measure_preimage mA2.nullMeasurableSet
  have J2 : (omLaw.prod (levelLaw 0)) (put ⁻¹' A2) = (omLaw.prod (levelLaw 0)) (put ⁻¹' A1) * ∏ j ∈ T, levelLaw (b' j) (C' j) := J1
  rw [k1, ← k4, J2, k3, k2, hprod, mul_assoc]
  congr 1
  rw [mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not S (fun n => (v n).1 ≠ 0) fun n => levelLaw 0 (C n)

/-- **The raw fields are independent free fields**, given everything else. -/
theorem raw_law (hf : S44.Q13_fresh) : law.map (fun w => (q0 w, V.raw w)) = (law.map q0).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
  refine prod_of_rect meas_q0 V.meas_raw fun K mK S C mC => ?_
  let c : Smp → S → ℕ × Fin 3 := fun w n => V.cd (smp w) n
  have mc : Measurable c := measurable_pi_iff.2 fun n => (V.meas_cd n).comp P650.meas_smp
  have ms : ∀ v, MeasurableSet {w | c w = v} := fun v => mc (measurableSet_singleton v)
  have m1 : MeasurableSet {w | q0 w ∈ K} := meas_q0 mK
  have m2 : MeasurableSet {w | q0 w ∈ K ∧ ∀ n ∈ S, V.raw w n ∈ C n} := m1.inter (V.meas_raw (MeasurableSet.pi S.countable_toSet fun n _ => mC n))
  rw [split_sum ms m2, split_sum ms m1, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun v => ?_
  let v' : ℕ → ℕ × Fin 3 := fun n => if h : n ∈ S then v ⟨n, h⟩ else (0, 0)
  have e : {w | c w = v} = {w | ∀ n ∈ S, V.cd (smp w) n = v' n} := by
    ext w
    constructor
    · intro h n hn
      show _ = if h : n ∈ S then v ⟨n, h⟩ else (0, 0)
      rw [dite_eq_left hn]; exact congrFun h ⟨n, hn⟩
    · intro h
      funext n
      have := h n.1 n.2
      show _ = v n
      have h2 : v' n.1 = v n := by
        show (if h : n.1 ∈ S then v ⟨n.1, h⟩ else (0, 0)) = _
        rw [dite_eq_left n.2]
      rw [← h2]; exact this
  rw [e]
  exact cell V hf S v' mK mC

end CriticalFK.P1720
