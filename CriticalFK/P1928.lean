import CriticalFK.P1928Draw
import CriticalFK.P1928Read
import CriticalFK.P1742Corner

/-! P1928: every buffered regular completion is a stage (`P1488.GapCompletion`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1928
open I01 S03 ST1 P506 P579 P1487 P1492

variable {n : ℕ+} {M : ST1.Decorated n}

theorem slotAt_sd (T : EmbeddedDisk M) (k : ℤ) : P1488.slotAt T k = sd T (k % (T.filling.1 : ℤ)).toNat := rfl

/-- The numbers behind the anchors: `x` is `d` or `-d` of the run, `o` the offset, `c` the offset of the record. -/
theorem anchor_bound {v D P near path o d ho : ℝ} (hD : 20*v < D) (hP : 1 ≤ v*P) (hP0 : 0 < P) (h1 : v*P ≤ near)
    (h2 : near < v*P + 1) (h3 : |path| < v/5*P) (h4 : |o| < v/10*P) (h5 : |ho - near| < v/200*P) (h6 : ho = path + d) :
    0 < d ∧ 0 < d - o ∧ d - o ≤ D*P ∧ 0 < d + o ∧ d + o ≤ D*P := by
  rw [abs_lt] at h3 h4 h5
  have : 20*v*P < D*P := mul_lt_mul_of_pos_right hD hP0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

section Stage
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {D : EmbeddedDisk M} {w : PassageView} {q : Charge}
  {seed : ℕ → Option ℕ} {c : ℕ → List Bool} {k : ℕ}

theorem stage_of (he : e.Valid d) (hh : e.hasHelper = true) (hP0 : 0 < P) (hv : 1 ≤ (e.regime.v : ℝ)*P) (gD : DiskGeometry D)
    (hR : Runs D.filling w.trace.steps w.trace.survivor) (hp : w.trace.perimeter = D.filling.1)
    (hA : w.aperture = w.trace.aperture (w.label e) (!e.half.forward)
      (if e.half.forward then w.base + outerCut e r true else w.base - outerCut e r false))
    (B : Buff e r P w q) (q1 : q.aperture = w.aperture) (q2 : w.trace.apertureSlot w.aperture.step (w.label e) = some q.slot)
    (q3 : q.before = polygonsBefore (w.trace.fillingAt w.aperture.step) seed c k)
    (q4 : q.before.place q.slot = some (q.run.key, q.position))
    (q5 : q.before.run (seed k) (c k) = some q.run) (hreg : RegularRecord e r P (passageRecord e r P w)) :
    ∃ W : P1488.Stage M, W.disk = D ∧ W.trace = w.trace ∧ W.base = w.base ∧ W.Ok e r P ∧ W.Reads e r P (passageRecord e r P w) := by
  have hkind : e.kind = .positive ∨ e.kind = .negative := by simpa [PassageCase.hasHelper] using hh
  -- the aperture
  have hpast : e.kind = .positive → w.aperture.step + 1 ≤ w.base - outerCut e r false ∧ ¬ w.trace.Inside (w.label e) w.aperture.step ∧
      ∀ u, w.aperture.step < u → u ≤ w.base - outerCut e r false → w.trace.Inside (w.label e) u := by
    intro h
    have hf : e.half.forward = false := he.2.2.2.2.1 (.inl h)
    have hk : w.aperture.kind = .positive := by
      rcases B.kind with h1 | ⟨h1, -⟩
      · rw [h1, h]
      · rw [h] at h1; cases h1
    simp only [hf, Bool.not_false, Bool.false_eq_true, ite_false] at hA
    rw [hA] at hk ⊢
    exact past_read hk
  have hfut : e.kind = .negative → w.base + outerCut e r true ≤ w.aperture.step ∧ w.aperture.step ≤ w.trace.steps.length ∧
      (∀ u, w.base + outerCut e r true ≤ u → u ≤ w.aperture.step → w.trace.Inside (w.label e) u) ∧
      (w.aperture.step < w.trace.steps.length → ¬ w.trace.Inside (w.label e) (w.aperture.step + 1)) ∧
      (w.aperture.kind = .survivor → w.aperture.step = w.trace.steps.length) := by
    intro h
    have hf : e.half.forward = true := he.2.2.2.2.2 h
    have hk : w.aperture.kind = .negative ∨ w.aperture.kind = .survivor := by
      rcases B.kind with h1 | ⟨-, h1⟩
      · exact .inl (by rw [h1, h])
      · exact .inr h1
    simp only [hf, Bool.not_true, ite_true] at hA
    rw [hA] at hk ⊢
    exact future_read hk
  have hcuts := B.cuts
  have hstep : w.aperture.step ≤ w.trace.steps.length := by
    rcases hkind with h | h
    · have := (hpast h).1; omega
    · exact (hfut h).2.1
  -- the disk in use and the starting polygon
  obtain ⟨gU, fU⟩ := P1930.child_facts gD hR hstep
  let U : EmbeddedDisk M := (drawTrace w.trace D).child w.aperture.step
  change DiskGeometry U at gU
  change U.filling = _ at fU
  have hG : P587.Good k q.before := by rw [q3]; exact P587.good_before _ _ _ _
  have hI : Inv U q.before := by rw [q3, ← fU]; exact inv_before gU _ _ _
  obtain ⟨K, T, hK, hT, gT, hRT, hpT, h0, hfl, hce⟩ := run_poly hI q5
  have hF := (P574.run_some q5).1
  have hbound : ∀ s x, q.before.place s = some (q.run.key, x) → x < q.run.filling.1 := by
    intro s x hs
    obtain ⟨F', f1, f2⟩ := hG.bound _ _ hs
    dsimp only at f1 f2
    rw [hF] at f1
    rw [Option.some.inj f1]; exact f2
  have hpos := hbound _ _ q4
  obtain ⟨y₀, -, hy₀⟩ := P587.run_from q5
  have hslot := hbound _ _ hy₀
  have hKF : K.filling.1 = q.run.filling.1 := by rw [hK.filling]
  have hJ : q.slot < U.filling.1 := by
    have := P580.alive_zero (w.trace.fillingAt w.aperture.step) seed c k (y := q.slot) (by rw [← q3, q4]; rfl)
    rwa [fU]
  have hF0 : 0 < q.run.filling.1 := by omega
  have hoff := offset_mod q hpos hslot
  have hblue := (hK.slot _ _ q4).2
  obtain ⟨-, r2, r3, -⟩ := reroot_sd hT
  have v0 : (0:ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  have vD : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast he.1.2.2.2.2.2.1
  have hDP : 0 ≤ (e.regime.D:ℝ)*P := mul_nonneg (by linarith) hP0.le
  have hplace : ∀ {j : ℤ}, |(j:ℝ)| ≤ (e.regime.D:ℝ)*P →
      q.before.place (((q.slot:ℤ) + j) % (U.filling.1 : ℤ)).toNat = some (q.run.key, (((q.position:ℤ) + j) % (q.run.filling.1 : ℤ)).toNat) := by
    intro j hj
    exact place_int q4 hF (by omega) hF0 hDP (fun b => fU ▸ B.intact b) hj
  let W : P1488.Stage M := ⟨D, w.trace, w.base, w.aperture.step, q.slot, T, q.run.trace, q.offset⟩
  have hWU : W.used = U := rfl
  refine ⟨W, rfl, rfl, rfl, ?_, ?_⟩
  · exact {
      geo := gD
      runs := hR
      perimeter := hp
      cuts := hcuts
      kind := hkind
      past := hpast
      future := fun h => by
        obtain ⟨a1, a2, a3, a4, -⟩ := hfut h
        exact ⟨a1, a2, a3, a4⟩
      slot := q2
      clear := fun u h1 h2 => by
        rcases hkind with h | h
        · have hf : e.half.forward = false := he.2.2.2.2.1 (.inl h)
          obtain ⟨a1, a2⟩ := h1 h
          exact B.clear u (by simp only [hf, Bool.false_eq_true, ite_false]; exact a1) (by simp only [hf, Bool.false_eq_true, ite_false]; exact a2)
        · have hf : e.half.forward = true := he.2.2.2.2.2 h
          obtain ⟨a1, a2⟩ := h2 h
          exact B.clear u (by simp only [hf, ite_true]; exact a1) (by simp only [hf, ite_true]; exact a2)
      ends := fun u hu hu' => by
        refine B.ends u (hu.imp_right fun h => ⟨h, fun hs => ?_⟩)
        rcases B.kind with h1 | ⟨h1, -⟩
        · rw [hs] at h1; rcases hkind with h2 | h2 <;> rw [h2] at h1 <;> cases h1
        · have h3 := (hfut h1).2.2.2.2 hs
          change u = w.aperture.step + 1 at h
          change u ≤ w.trace.steps.length at hu'
          omega
      width := B.width
      central := B.central
      polyGeo := gT
      polyFlags := by
        change T.flags ⊆ U.flags
        rw [hfl]
        intro t ht
        obtain ⟨a, ha⟩ := ((good hK.geo).flags_iff t).1 ht
        obtain ⟨b, hb⟩ := hK.darts ⟨a, rfl⟩
        exact ((good gU).flags_iff t).2 ⟨b, hb.trans ha⟩
      polyCell := by change T.cell ⊆ U.cell; rw [hce]; exact hK.cell
      polyBlue := r3.trans hblue
      polyRuns := hRT
      polyPerimeter := hpT
      long := B.long
      polyWidth := B.helperWidth
      polyCentral := B.helper
      offset := B.shift
      arc := fun j hj => by
        change P1488.slotAt T (q.offset + j) = P1488.slotAt U (q.slot + j)
        have h1 : P1488.slotAt T (q.offset + j) = P1488.slotAt K (q.position + j) := by
          refine P1930.reroot_slot hT h0 ?_
          rw [hKF]
          have := (hoff.add_right j).add_right (q.run.slot : ℤ)
          rw [show (q.position : ℤ) - q.run.slot + j + q.run.slot = q.position + j by ring] at this
          exact this.symm
        rw [h1, slotAt_sd, slotAt_sd, hKF]
        exact (hK.slot _ _ (hplace hj)).1 }
  · have hq : (if e.hasHelper then w.charge else none) = some q := by rw [ite_eq_left hh, B.charge]
    have hho : ∀ a, |((passageRecord e r P w).helperOffsets a : ℝ) - (seamNear e P : ℝ)| < (e.regime.v : ℝ)/200 * P := by
      have h := hreg.2.2.2.2.2.2.2.2.2.2.2
      rw [ite_eq_left hh] at h
      obtain ⟨-, -, -, -, h, -⟩ := h
      exact h
    let up : ℤ := if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ)
    have hval : ∀ a, (passageRecord e r P w).helperOffsets a = q.run.trace.path (helperInner e r) a +
        (q.anchorDistance w.trace (w.label e + if a = 0 then up else -up) (decide (a = 0)) : ℤ) := by
      intro a
      have hc : helperInner e r ≤ q.run.trace.steps.length := B.inner.trans B.long
      rw [← P1504.run_path q.run q.tail hc a]
      simp only [passageRecord, hq, Option.map_some, Option.getD_some]
      rfl
    have n1 : (e.regime.v:ℝ)*P ≤ seamNear e P := Nat.le_ceil _
    have n2 : (seamNear e P : ℝ) < (e.regime.v:ℝ)*P + 1 := Nat.ceil_lt_add_one (by linarith)
    have hbd := fun a => anchor_bound vD hv hP0 n1 n2 (B.helper _ a le_rfl) B.shift (hho a) (by rw [hval a]; push_cast; rfl)
    have key : ∀ (L : ℤ) (b : Bool) (δ : ℤ), 0 < q.anchorDistance w.trace L b → |(δ:ℝ)| ≤ (e.regime.D:ℝ)*P →
        δ = (if b then (q.anchorDistance w.trace L b : ℤ) else -(q.anchorDistance w.trace L b : ℤ)) - q.offset →
        w.trace.apertureSlot w.aperture.step L = some (((q.slot : ℤ) + δ) % (U.filling.1 : ℤ)).toNat := by
      intro L b δ h1 h2 h3
      obtain ⟨s, x, h4, h5, h6⟩ := anchor_read h1 hslot hbound
      rw [q1] at h4
      rw [h4]
      refine congrArg some (hG.inj _ _ _ h5 ?_)
      rw [hplace h2]
      congr 2
      have h7 : ((q.position : ℤ) + δ) % (q.run.filling.1 : ℤ) = x := by
        rw [h6, h3]
        generalize (if b then (q.anchorDistance w.trace L b : ℤ) else -(q.anchorDistance w.trace L b : ℤ)) = m
        have := (hoff.neg).add_left ((q.position : ℤ) + m)
        rw [show (q.position : ℤ) + m + -(q.position - q.run.slot) = q.run.slot + m by ring] at this
        rw [show (q.position : ℤ) + (m - q.offset) = q.position + m + -q.offset by ring]
        exact this
      rw [h7, Int.toNat_natCast]
    obtain ⟨a1, a2, a3, -, -⟩ := hbd 0
    obtain ⟨b1, -, -, b4, b5⟩ := hbd 1
    have e0 := hval 0
    have e1 := hval 1
    simp only [Fin.isValue, ite_true, decide_true, one_ne_zero, ite_false, decide_false] at a1 a2 a3 b1 b4 b5 e0 e1
    exact {
      before := rfl
      after := rfl
      offsets := fun _ _ => rfl
      helper := by simp only [passageRecord, hq, Option.map_some]; rfl
      seam := fun h => by simp only [passageRecord, h, ite_true]; rfl
      anchors := by
        refine ⟨q.anchorDistance w.trace (w.label e + up) true - q.offset, q.anchorDistance w.trace (w.label e + -up) false + q.offset,
          ⟨by exact_mod_cast a2, by push_cast; exact a3⟩, ⟨by exact_mod_cast b4, by push_cast; exact b5⟩, ?_, ?_, ?_, ?_⟩
        · refine key _ true _ (by exact_mod_cast a1) ?_ rfl
          push_cast
          rw [abs_of_pos a2]; exact a3
        · have := key (w.label e + -up) false (-(q.anchorDistance w.trace (w.label e + -up) false + q.offset)) (by exact_mod_cast b1) (by
            push_cast
            rw [abs_neg, abs_of_pos b4]; exact b5) (by simp only [Bool.false_eq_true, ite_false]; ring)
          rw [← sub_eq_add_neg] at this
          exact this
        · rw [e0]; change _ = q.run.trace.path _ 0 + (q.offset + _); ring
        · rw [e1]; change _ = q.run.trace.path _ 1 + (_ - q.offset); ring }

end Stage

/-- **Every buffered regular completion is a stage.** -/
theorem GapCompletion_of : CriticalFK.P1488.GapCompletion := by
  intro e d he hh
  have v0 : (0:ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  refine ⟨1/(e.regime.v:ℝ), fun r P _ hP grid red a z hreg hb => ?_⟩
  have hv : 1 ≤ (e.regime.v:ℝ)*P := by rw [div_le_iff₀ v0] at hP; linarith
  obtain ⟨-, hP0, q, B⟩ := buff_of he hh hb
  have hkind : e.kind = .positive ∨ e.kind = .negative := by simpa [PassageCase.hasHelper] using hh
  have hk0 : e.kind ≠ .none := by rcases hkind with h | h <;> rw [h] <;> decide
  have hJ : Coloured.ExactAt red z.joined := z.2.choose_spec.2.1
  have hE := P503.DiskEncoding_of.1 _ z.1.1.main.disk.1 z.1.1.main.disk.2
  have hA : (actualView e r a z.1).aperture = P580.readAperture z.1.1 z.1.2 (outerCut e r e.half.forward) a e.half.coordinate (!e.half.forward) := by
    unfold actualView P580.readAperture
    simp only [hk0, ite_false, Nat.ceil_natCast]
    cases e.half.forward <;> rfl
  obtain ⟨c1, -, c3, c4, c5, c6⟩ := P580.charge_data B.charge
  have c1' : q.aperture = (actualView e r a z.1).aperture := c1.trans hA.symm
  rw [c1'] at c3 c4 c6
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := stage_of (D := Coloured.interiorAt red z.joined) (w := actualView e r a z.1) he hh hP0 hv (P1742.geo hJ)
    (GapDrawing_of.2 _ _ hE.1 hE.2.1) (P587.code_facts _ _).2.1 (by
      unfold actualView
      simp only [hk0, ite_false]
      cases e.half.forward <;> rfl) B c1' c3 c4 c5 (c4 ▸ c6) hreg
  exact ⟨W, w1, w2, w3, w4, w5⟩

end CriticalFK.P1928

#print axioms CriticalFK.P1928.GapCompletion_of
