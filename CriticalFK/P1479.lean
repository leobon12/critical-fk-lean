import CriticalFK.P1479Limit
import CriticalFK.P1479Pin

/-! P1479: `P1377.Gap1`. An entry of the list of a birth is, after finitely many negative children, the target of its caller; its edge lies in
every survivor of this caller, and these survivors shrink to a point. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1479
open S48 S07 I01

theorem child_address (s : Bool) (a : List ℕ) (i : ℕ) : P873.child (sideAddress s a) i = sideAddress s (a ++ [i]) := by
  cases s <;> cases a <;> simp [sideAddress, P873.child]

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}

/-- A child is detached by a step, from some size on. -/
theorem detached_ev (g : P1376.Good (P660.oneData P x H L) ()) (hp : P660.PlacedAt Φ P x q e H) (s : Bool) (a : List ℕ) (i : ℕ) :
    ∀ᶠ j in atTop, ∃ d ev, finiteCaller (x j) (sideAddress s a) = some d ∧
      finiteCaller (x j) (sideAddress s (a ++ [i])) = some (detachedCaller (x j).2.1 d ev) := by
  have h1 : ∃ᶠ j in atTop, ∃ c, finiteCaller (x j) (P873.child (sideAddress s a) i) = some c := by
    rw [child_address]
    exact (((hp 1 one_pos).2 s (a ++ [i])).mono fun j ⟨c, h, _⟩ => ⟨c, h⟩).frequently
  obtain ⟨f, ε, r, η, -, -, h⟩ := g.req (sideAddress s a) i h1
  filter_upwards [h] with j ⟨_, l, ev, c, _, _, h2, h3⟩
  rw [child_address] at h3
  exact ⟨c, ev, h2, h3⟩

/-- The callers which are born are the fresh callers of I01. -/
theorem birth_ev (g : P1376.Good (P660.oneData P x H L) ()) (hp : P660.PlacedAt Φ P x q e H) (s : Bool) (a : List ℕ) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (x j) (sideAddress s a) = some c → c.fresh = true →
      ∃ D pos, c = freshCaller (x j).2.1 D pos := by
  rcases List.eq_nil_or_concat a with rfl | ⟨a, i, rfl⟩
  · refine Eventually.of_forall fun j c hc _ => ?_
    rw [P1374.side_caller] at hc
    obtain ⟨r, -, hc⟩ := Option.bind_eq_some_iff.1 hc
    exact ⟨_, _, (Option.some.inj hc).symm⟩
  · rw [List.concat_eq_append]
    filter_upwards [detached_ev g hp s a i] with j ⟨d, ev, _, h2⟩ c hc hf
    cases h2.symm.trans hc
    rcases P957.detached_shape (x j).2.1 d ev with ⟨pos, h⟩ | ⟨-, h⟩
    · exact ⟨_, _, h⟩
    · rw [h] at hf; cases hf

/-- A birth of the limit has its whole rim. -/
theorem fresh_whole (h0 : Φ.start = none) {z : Z} {a : List ℕ} (h : Φ.Fresh z a) : Φ.rim z a = Rim.whole a := by
  rcases List.eq_nil_or_concat a with rfl | ⟨a, i, rfl⟩
  · change startRim Φ.start = _; rw [h0]; rfl
  · rw [List.concat_eq_append] at h ⊢
    have h1 := h.1
    rw [P660.rim_snoc] at h1 ⊢
    rcases P1232.child_window (Φ.rim z a) (Φ.path z a) i (a ++ [i]) with h2 | ⟨h2, -⟩
    · exact h2
    · exfalso
      have h3 : ∀ b, (Φ.rim z b).birth.length ≤ b.length := by
        intro b
        induction b using List.reverseRecOn with
        | nil => change (startRim Φ.start).birth.length ≤ 0; rw [h0]; exact le_rfl
        | append_singleton b k ih =>
          rw [P660.rim_snoc]
          rcases P1232.child_window (Φ.rim z b) (Φ.path z b) k (b ++ [k]) with h | ⟨h, -⟩
          · rw [h]; exact le_rfl
          · rw [h]; exact ih.trans (by simp)
      have h4 := h3 a
      rw [← h2, h1] at h4
      simp at h4

/-- What `EntryNear` says of an entry of the list which was born at `a`. -/
theorem entry_read (h0 : Φ.start = none) {z : Z} (hm : P661.GoodMarks Φ z) {η : ℝ} {k : ℕ} {y : FiniteSample k}
    {d : FanCaller (ST1.representative y.1.1)} {a b : List ℕ} {m : ℕ} (hb : (Φ.rim z b).birth = a) (h : EntryNear Φ η y d z b m) :
    ∃ t, d.targetAt y m = some t ∧ (Open Φ z a m b → t ∈ d.disk.boundary ∧
      |(d.disk.boundary.idxOf t : ℝ) / d.disk.filling.1 - placeAt Φ z b m| < η) ∧ (¬ Open Φ z a m b → t ∉ d.disk.boundary) := by
  have ee : entryAt Φ z b m = Φ.marks z a (m + 1) := by unfold entryAt; rw [hb]
  obtain ⟨t, h1, h2⟩ := h fun _ => by rw [ee, h0]; exact hm.1 a (m + 1)
  rw [ee] at h2
  refine ⟨t, h1, fun ho => ?_, fun ho => ?_⟩
  · rwa [ite_eq_left ho.2] at h2
  · rwa [ite_eq_right fun h3 => ho ⟨hb, h3⟩] at h2

/-- **The edge of an entry lies in all survivors of one fixed caller.** -/
theorem edge_survives (h0 : Φ.start = none) (hst : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1)
    (g : P1376.Good (P660.oneData P x H L) ()) (hp : P660.PlacedAt Φ P x q e H) (hr : 0 < q.1) {s : Bool} {a : List ℕ}
    (hz : Routed Φ (q.2 s)) (hf : Φ.Fresh (q.2 s) a) (n : ℕ) :
    ∃ c : List ℕ, ∀ᶠ j in atTop, (P1377.targetCell (P660.oneData P x H L) (sideAddress s a) n j).Nonempty ∧
      ∀ i y, requestState (x j) (sideAddress s (a ++ c)) i = some y →
        P1377.targetCell (P660.oneData P x H L) (sideAddress s a) n j ⊆ H j '' y.disk.cell := by
  set z := q.2 s with hzd
  have hw := fresh_whole h0 hf
  have hmk := hz.side.marks
  have hstart : Open Φ z a n a := ⟨hf.1, by rw [hw]; exact hmk.1 a (n + 1)⟩
  obtain ⟨c, c1, c2⟩ := route hz n n a (by rw [hw]; refine ⟨one_pos, ?_, ?_⟩ <;> simp [Rim.whole, Rim.own]) hstart
    fun i _ h => by omega
  refine ⟨c, ?_⟩
  have hbirth : ∀ b, b <+: c → (Φ.rim z (a ++ b)).birth = a := fun b hb => (c1 b hb).1
  -- the place of the entry on the last rim
  have hown : 0 < (Φ.rim z (a ++ c)).own (Φ.marks z a (n + 1)) := by
    have h1 := P660.state (a := a ++ c) (d := (a ++ c).length) hst le_rfl (fun j _ => hz.step _) hz.aims _ le_rfl
    have h2 := h1.inside
    rw [List.take_length] at h2
    exact (h2 _ (c1 c List.prefix_rfl).2).1
  set m := Φ.marks z a (n + 1) with hmd
  obtain ⟨m0, m1⟩ : m ∈ Ioo (0 : ℝ) 1 := hmk.1 a (n + 1)
  have hsz : 0 < q.1 * Φ.size z a := mul_pos hr (P660.size_pos hz.step a [])
  obtain ⟨η, hη, e1, e2, e3, e4, e5⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (Φ.rim z (a ++ c)).own m ∧ η ≤ m / 2 ∧ η ≤ 1 - m ∧
      η ≤ q.1 * Φ.size z a / 2 ∧ (n : ℝ) < 1 / η := by
    refine ⟨min (min (min ((Φ.rim z (a ++ c)).own m) (m / 2)) (min (1 - m) (q.1 * Φ.size z a / 2))) (1 / (n + 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < 1 - m := by linarith
      positivity
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · have h1 : 0 < 1 - m := by linarith
      have h2 := one_div_le_one_div_of_le (a := min (min (min ((Φ.rim z (a ++ c)).own m) (m / 2)) (min (1 - m) (q.1 * Φ.size z a / 2)))
        (1 / ((n : ℝ) + 2))) (by positivity) (min_le_right _ _)
      rw [one_div_one_div] at h2
      linarith
  have hall : ∀ᶠ j in atTop, ∀ b ∈ c.inits.toFinset, ∃ d, finiteCaller (x j) (sideAddress s (a ++ b)) = some d ∧
      CallerNear Φ η (P j) (pairAreaUnit (P j)) q.1 (x j).2.1 (H j) (S08.closureExtension (e s)) d z (a ++ b) True :=
    (Filter.eventually_all_finset _).2 fun b _ => (hp η hη).2 s (a ++ b)
  have hdet : ∀ᶠ j in atTop, ∀ b ∈ c.inits.toFinset, ∀ b' i, b = b' ++ [i] → ∃ d ev,
      finiteCaller (x j) (sideAddress s (a ++ b')) = some d ∧
      finiteCaller (x j) (sideAddress s (a ++ (b' ++ [i]))) = some (detachedCaller (x j).2.1 d ev) := by
    refine (Filter.eventually_all_finset _).2 fun b _ => ?_
    rcases List.eq_nil_or_concat b with rfl | ⟨b, i, rfl⟩
    · exact Eventually.of_forall fun j b' i h => by simp at h
    · filter_upwards [detached_ev g hp s (a ++ b) i] with j hj b' i' h
      rw [List.concat_eq_append] at h
      obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      cases h'
      rw [← List.append_assoc]; exact hj
  filter_upwards [hall, hdet, birth_ev g hp s a, g.scale.eventually_ge_atTop (2 / (q.1 * Φ.size z a / 2 * m)),
    g.scale.eventually_gt_atTop 0] with j k1 k2 k3 k4 hP
  have k1 : ∀ b, b <+: c → _ := fun b hb => k1 b (List.mem_toFinset.2 ((List.mem_inits _ _).2 hb))
  have k2 : ∀ b' i, b' ++ [i] <+: c → _ := fun b' i hb => k2 _ (List.mem_toFinset.2 ((List.mem_inits _ _).2 hb)) b' i rfl
  change 0 < P j at hP
  change _ ≤ P j at k4
  obtain ⟨c0, a1, a2⟩ := k1 [] List.nil_prefix
  rw [List.append_nil] at a1 a2
  have hc0 : c0.fresh = true := by rw [a2.2.2.2.1]; exact decide_eq_true hf
  obtain ⟨t, t1, t2, -⟩ := entry_read h0 hmk hf.1 (a2.2.2.2.2.2.2.2.2.1 n e5)
  have t2 := (t2 hstart).1
  -- the target cell
  have hcell : P1377.targetCell (P660.oneData P x H L) (sideAddress s a) n j = H j '' P1377.targetEdge (x j).2.1 c0 n := by
    unfold P1377.targetCell
    have : finiteCaller ((P660.oneData P x H L).finite j ()) (sideAddress s a) = some c0 := a1
    rw [this]; rfl
  rw [hcell]
  refine ⟨(edge_nonempty c0 t1 t2).image _, ?_⟩
  -- the caller at the end of the route
  obtain ⟨d, b1, b2⟩ := k1 c List.prefix_rfl
  have hkeep : Keeps c0 c0 t := by
    obtain ⟨D, pos, rfl⟩ := k3 c0 a1 hc0
    exact Keeps.birth t2
  obtain ⟨r1, r2⟩ := keeps_route hkeep a1 c (fun b i hb => by
    obtain ⟨d', ev, u1, u2⟩ := k2 b i hb
    obtain ⟨d'', w1, w2⟩ := k1 _ hb
    cases u2.symm.trans w1
    refine ⟨d', ev, u1, u2, ?_, fun hl => ?_⟩
    · rw [w2.2.2.2.1]
      refine decide_eq_false fun hfr => ?_
      have := hfr.1.symm.trans (hbirth _ hb)
      simp at this
    · obtain ⟨t', v1, v2, -⟩ := entry_read h0 hmk (hbirth _ hb) (w2.2.2.2.2.2.2.2.2.1 n e5)
      rw [hl, t1] at v1
      cases v1
      exact (v2 (c1 _ hb)).1) d b1
  have hlist : ∀ i, d.targetAt (x j).2.1 i = c0.targetAt (x j).2.1 i := P1378.target_same r1.pool r1.rim
  obtain ⟨t', v1, v2, -⟩ := entry_read h0 hmk (hbirth c List.prefix_rfl) (b2.2.2.2.2.2.2.2.2.1 n e5)
  have v1' := v1
  rw [hlist, t1] at v1
  cases v1
  obtain ⟨v2, v3⟩ := v2 (c1 c List.prefix_rfl)
  have hact : t ≠ d.active := by
    rcases eq_or_ne c [] with hc | hc
    · subst hc
      rw [List.append_nil] at b1
      cases a1.symm.trans b1
      obtain ⟨D, pos, rfl⟩ := k3 c0 a1 hc0
      have hseed := abs_lt.1 (a2.2.2.2.2.2.2.2.1 n e5)
      rw [hf.1] at hseed
      have hper := abs_lt.1 a2.1
      change -η < targetSeed (x j).2.1.2 D.key n - m ∧ targetSeed (x j).2.1.2 D.key n - m < η at hseed
      change -η < (D.filling.1 : ℝ) / P j - q.1 * Φ.size z a ∧ _ at hper
      refine ne_active_birth (D := D) (pos := pos) (P505.finiteCaller_injective _ _ a1) t1 (by linarith [hseed.2]) ?_
      have h1 : q.1 * Φ.size z a / 2 * P j ≤ D.filling.1 := by
        rw [← le_div_iff₀ hP]; linarith [hper.1]
      have h2 : m / 2 ≤ targetSeed (x j).2.1.2 D.key n := by linarith [hseed.1]
      have h3 : 2 ≤ P j * (q.1 * Φ.size z a / 2 * m) := (div_le_iff₀ (by positivity)).1 k4
      calc (1 : ℝ) ≤ m / 2 * (q.1 * Φ.size z a / 2 * P j) := by linarith
        _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by linarith)
    · refine ne_active_old (r2 hc) v2 (Nat.pos_of_ne_zero fun h => ?_)
      have hnf : ¬ Φ.Fresh z (a ++ c) := fun hfr => by
        have := hfr.1.symm.trans (hbirth c List.prefix_rfl)
        exact hc (by simpa using this)
      have hpl : placeAt Φ z (a ++ c) n = (Φ.rim z (a ++ c)).own m := by
        unfold placeAt entryAt
        rw [ite_eq_right hnf, hbirth c List.prefix_rfl]
      rw [h, hpl, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hown] at v3
      linarith
  have htar : d.target (x j).2.1 = some t := by
    refine target_first d v1' r1.mem hact fun i hi u hu hu' => ?_
    have hin : (i : ℝ) < 1 / η := lt_trans (by exact_mod_cast hi) e5
    obtain ⟨u', w1, -, w3⟩ := entry_read h0 hmk (hbirth c List.prefix_rfl) (b2.2.2.2.2.2.2.2.2.1 i hin)
    cases hu.symm.trans w1
    exact w3 (c2 i hi) (r1.sub u hu')
  intro i y hy
  exact image_mono (edge_sub c0 t1 (target_stays b1 htar v2 i y hy).2)

/-- One good sample. -/
theorem targets_cauchy (h0 : Φ.start = none) (hst : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1)
    (hq : P1376.Typical Φ q) (hz : ∀ s, Routed Φ (q.2 s)) (hS : P660.Seen Φ P x q e H L)
    (hM : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) :
    P1377.TargetsCauchy (P660.oneData P x H L) := by
  have g := P1376.good_of h0 hq hS hM hR
  have hE := (P1179.one_mesh_iff.1 hM).2.1
  have hr := hS.2.2.1
  have hp := hS.2.2.2.2.1
  intro A hA n
  obtain ⟨s, a, rfl⟩ : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
  have hf : Φ.Fresh (q.2 s) a := by
    obtain ⟨j, ⟨c, h1, h2⟩, c', h3, h4⟩ := (hA.and ((hp 1 one_pos).2 s a)).exists
    cases Option.some.inj ((show finiteCaller (x j) (sideAddress s a) = some c from h1).symm.trans h3)
    have := h4.2.2.2.1
    rw [h2] at this
    exact of_decide_eq_true this.symm
  obtain ⟨c, hc⟩ := edge_survives h0 hst g hp hr (hz s) hf n
  obtain ⟨b, dir, hv⟩ := P1379.node_eq h0 hS hq.pair s (a ++ c)
  have hl : 0 < q.1 * Φ.size (q.2 s) (a ++ c) := mul_pos hr (P660.size_pos (hq.pair s).2.1 _ [])
  refine pinned g hE hv (fun t ht => ?_) hc
  obtain ⟨τ, h1, h2, h3⟩ := jumps_late ((hq.pair s).1.regular (a ++ c)) (hq.clock s (a ++ c)) hl ht
  refine ⟨τ, h1, ?_, h3⟩
  have hlife : (P1153.life (P661.nodeLim Φ b q.1 dir (q.2 s) (a ++ c))).toReal =
      q.1 * Φ.size (q.2 s) (a ++ c) * (Φ.path (q.2 s) (a ++ c)).1.toReal :=
    ENNReal.toReal_ofReal (mul_nonneg hl.le ENNReal.toReal_nonneg)
  unfold P1376.upTo
  rw [hlife]
  exact NNReal.le_toNNReal_of_coe_le (by linarith)
end

/-- **Target edges of a fixed birth converge.** -/
theorem Gap1_of : CriticalFK.P1377.Gap1 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  have hp := hΦ.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hz : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, Routed Φ (q.2 s) := ae_all_iff.2 fun s =>
    Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (routed_ae hΦ))
  filter_upwards [P1376.typical_ae hΦ, hz] with q h1 h2
  intro P x e H L hS hM hR
  exact targets_cauchy h0 hΦ.2.2.1 h1 h2 hS hM hR

end CriticalFK.P1479
#print axioms CriticalFK.P1479.Gap1_of
