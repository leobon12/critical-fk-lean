import CriticalFK.P660Place
import CriticalFK.P660Cut

/-! P660: a caller of the mixed pair is near the node of its fan, when its partner in the capped disk is. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P660
open S48 S09 ST3 S03
open ST1 hiding Sphere

/-- The relation of darts of `MixedCut`. -/
def Same {x : FiniteMarked} {c : P191.CutCode} (e : TutteSide (representative x.1.2.1) ≃ RingDart c.2.2.1 c.2.2.2) (side : Bool)
    (J : I01.JoinedDisk (codeDisk c side).1 (codeDisk c side).2) (s : TutteSide (representative x.1.2.1))
    (s' : TutteSide (representative J.sample.1)) : Prop := ∃ d, e s = sideDart c side d ∧ J.darts s' = .inl (.inl d)

theorem cell_near {x : FiniteMarked} {c : P191.CutCode} {e : TutteSide (representative x.1.2.1) ≃ RingDart c.2.2.1 c.2.2.2}
    {E : Bool → Sphere ≃ₜ Sphere} {F : ∀ side, Frame (codeDisk c side)} {H : Source x.1 ≃ₜ Sphere} {η : ℝ} (hb : Beside η e E F H)
    {side : Bool} {C : I01.EmbeddedDisk (representative x.1.2.1)} {C' : I01.EmbeddedDisk (representative (F side).cap.sample.1)}
    (h : C.filling = C'.filling) (hs : ∀ a, Same e side (F side).cap (C.dart a) (C'.dart (h ▸ a))) (h0 : 0 < C.filling.1)
    {φ : ℂ → ℂ} (hφ : MapsTo φ (closedBall 0 1) (closedBall 0 1)) {δ : ℝ}
    (hn : ∀ p ∈ C'.cell, ∃ w ∈ closedBall (0 : ℂ) 1, dist ((F side).place p) (OnePoint.some (φ w)) < δ)
    (hE : ∀ u v : Sphere, dist u v < δ → dist (E side u) (E side v) < η) {emb : ℂ → Sphere}
    (hemb : ∀ w ∈ closedBall (0 : ℂ) 1, emb w = E side (OnePoint.some w)) :
    ∀ p ∈ C.cell, ∃ w ∈ closedBall (0 : ℂ) 1, dist (H p) (emb (φ w)) < 4 * η := by
  intro p hp
  obtain ⟨a, ha⟩ := cell_touch _ h0 hp
  obtain ⟨d, h1, h2⟩ := hs a
  obtain ⟨v, hv, p', hp', q, hq⟩ := hb.2 side _ _ d h1 h2
  obtain ⟨u, q', rfl, r, r', hr⟩ := ha v hv
  obtain ⟨w, hw, hw'⟩ := hn p' (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hp'⟩)))
  refine ⟨w, hw, ?_⟩
  rw [hemb _ (hφ hw)]
  have g1 := hb.1 u q' r
  have g2 := hb.1 v r' q
  rw [← hr] at g2
  have g3 := hE _ _ hw'
  have := dist_triangle4 (H (flagInclusion _ u q')) (H (flagInclusion _ u r)) (H (flagInclusion _ v q)) (E side ((F side).place p'))
  linarith [dist_triangle (H (flagInclusion _ u q')) (E side ((F side).place p')) (E side (OnePoint.some (φ w)))]

theorem pathNear_mono {ε ε' : ℝ} (h : ε ≤ ε') {k : ℕ} {b w v} (H : PathNearLate ε k b w v) : PathNearLate ε' k b w v := by
  obtain ⟨⟨t, h1, h2, h3, l, h4, h5⟩, h6⟩ := H
  exact ⟨⟨t, h1, h2.trans_le h, h3.trans_le h, l, fun s hs => ⟨(h4 s hs).1.trans_le h, (h4 s hs).2.trans_le h⟩,
    fun i c hi hc => (h5 i c hi hc).trans_le (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))⟩, h6.trans_le h⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The places of the entries of the list pass from the partner. -/
theorem entry_transfer {Φ : FanSpace T Z} {ε₀ ε : ℝ} (h : ε₀ ≤ ε) {k k' : ℕ} {x : I01.FiniteSample k} {x' : I01.FiniteSample k'}
    {c : I01.FanCaller (ST1.representative x.1.1)} {c' : I01.FanCaller (ST1.representative x'.1.1)} {z : Z} {a : List ℕ} {j : ℕ}
    (hr : SameRim x x' c c') (hf : c.disk.filling = c'.disk.filling) (hn : EntryNear Φ ε₀ x' c' z a j) : EntryNear Φ ε x c z a j := by
  intro h0
  obtain ⟨φ, hb, ht⟩ := hr
  obtain ⟨t', h1, h2⟩ := hn h0
  rw [ht j, Option.map_eq_some_iff] at h1
  obtain ⟨t, h3, rfl⟩ := h1
  have hm : φ t ∈ c'.disk.boundary ↔ t ∈ c.disk.boundary := by rw [hb]; exact List.mem_map_of_injective φ.injective
  refine ⟨t, h3, ?_⟩
  split_ifs at h2 ⊢ with h4
  · refine ⟨hm.1 h2.1, ?_⟩
    have h5 := h2.2
    rw [hb, P659.idxOf_map_perm, ← hf] at h5
    exact h5.trans_le h
  · exact fun h5 => h2 (hm.2 h5)

/-- All clauses except length, area and cell pass from the partner. -/
theorem caller_transfer {Φ : FanSpace T Z} {ε₀ ε P unit r P' unit' r' : ℝ} (hε₀ : 0 < ε₀) (h : ε₀ ≤ ε) {k k' : ℕ} {x : I01.FiniteSample k}
    {x' : I01.FiniteSample k'} {place : ST1.FlagSphere (ST1.representative x.1.1).1.val → Sphere}
    {place' : ST1.FlagSphere (ST1.representative x'.1.1).1.val → Sphere} {emb emb' : ℂ → Sphere}
    {c : I01.FanCaller (ST1.representative x.1.1)} {c' : I01.FanCaller (ST1.representative x'.1.1)} {z : Z} {a : List ℕ} {f}
    (hs : SameCaller x x' c c' f) (hr : SameRim x x' c c') (hd : a ≠ [] → I01.callerDirection x c = I01.callerDirection x' c')
    (hn : CallerNear Φ ε₀ P' unit' r' x' place' emb' c' z a True)
    (h1 : |(c.disk.filling.1 : ℝ) / P - r * Φ.size z a| < ε)
    (h2 : |unit * S03.diskVolume c.disk.filling.2 - (r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε)
    (h3 : ∀ p ∈ c.disk.cell, ∃ w ∈ closedBall (0 : ℂ) 1, dist (place p) (emb (Φ.view z a w)) < ε) :
    CallerNear Φ ε P unit r x place emb c z a True := by
  obtain ⟨⟨hf, -⟩, -, s2, s3, s4, s5, s6, s7⟩ := hs
  obtain ⟨-, -, -, n4, n5, n6, n7, n8, n9, n10⟩ := hn
  refine ⟨h1, h2, h3, s2.trans n4, s3.trans n5, fun ha => (hd ha).trans (n6 ha), ?_, fun j hj => ?_, fun j hj => ?_, fun _ => ?_⟩
  · rw [s6]; exact n7.trans_le h
  · rw [s7]
    exact (n8 j (hj.trans_le (one_div_le_one_div_of_le hε₀ h))).trans_le h
  · exact entry_transfer h hr hf (n9 j (hj.trans_le (one_div_le_one_div_of_le hε₀ h)))
  · rw [s4, s5, hf]
    exact pathNear_mono h (n10 trivial)

/-- The unit of area of a disk and of the pair. -/
theorem unit_ratio {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {k : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 r)) :
    Tendsto (fun j => I01.pairAreaUnit (P j) / areaUnit (k j)) atTop (𝓝 (r ^ 2)) := by
  have hPpos : ∀ᶠ j in atTop, 1 < P j := hP.eventually_gt_atTop 1
  have hkP : ∀ᶠ j in atTop, r / 2 < (k j : ℝ) / P j := hk.eventually (lt_mem_nhds (half_lt_self hr))
  have hk1 : Tendsto (fun j => (k j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hP.const_mul_atTop (half_pos hr))
    filter_upwards [hPpos, hkP] with j h1 h2
    rw [lt_div_iff₀ (by linarith)] at h2
    exact h2.le
  have hlP : Tendsto (fun j => Real.log (P j)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have h1 : Tendsto (fun j => Real.log ((k j : ℝ) / P j) / Real.log (P j)) atTop (𝓝 0) :=
    (((Real.continuousAt_log hr.ne').tendsto.comp hk)).div_atTop hlP
  have h2 : Tendsto (fun j => Real.log (k j) / Real.log (P j)) atTop (𝓝 1) := by
    have := h1.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hPpos, hk1.eventually_gt_atTop 1] with j h3 h4
    have h5 : Real.log (P j) ≠ 0 := (Real.log_pos h3).ne'
    rw [Real.log_div (by linarith) (by linarith)]
    field_simp
    ring
  have h3 := ((hk.div h2 one_ne_zero).pow 2)
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hPpos, hk1.eventually_gt_atTop 1] with j h4 h5
  have h6 : Real.log (P j) ≠ 0 := (Real.log_pos h4).ne'
  have h7 : Real.log (k j) ≠ 0 := (Real.log_pos h5).ne'
  have h8 : P j ≠ 0 := by linarith
  have h9 : (k j : ℝ) ≠ 0 := by linarith
  have h10 := Real.pi_ne_zero
  simp only [Pi.div_apply]
  unfold I01.pairAreaUnit areaUnit S03.v
  field_simp

end CriticalFK.P660
#print axioms CriticalFK.P660.unit_ratio
#print axioms CriticalFK.P660.cell_near
#print axioms CriticalFK.P660.caller_transfer
