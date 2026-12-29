import CriticalFK.P1491Rim

/-! P1491: what a converging sequence of explorations (`Traced`) says about rims: the whole disk and the detached disk of a jump follow simple
closed curves; hence `LongRim`, `Wide`, and `RimClose` for a detached disk. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

theorem piece_jordan {X : S48.StepData} (hg : S07.JumpGeometry X.branch) {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) :
    S07.JordanJump c := by
  unfold S48.StepData.piece at hc
  split at hc
  · exact absurd hc (by simp)
  · unfold S07.jumpComponent at hc
    split_ifs at hc with h
    exact (hg _ _ hc).1

theorem ext_cont (φ : S07.ClosureMap) : ContinuousOn (S48.ext φ) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine φ.continuous.congr fun z => ?_
  simp only [Set.domRestrict_apply, S48.ext, z.2, dite_true]

theorem ext_maps {φ : S07.ClosureMap} (h : MapsTo (S48.ext φ) (ball 0 1) (ball 0 1)) :
    MapsTo (S48.ext φ) (closedBall 0 1) (closedBall 0 1) := by
  have h1 := h.closure_of_continuousOn (by rw [closure_ball _ one_ne_zero]; exact ext_cont φ)
  rwa [closure_ball _ one_ne_zero] at h1

theorem unit_tendsto {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) : Tendsto (fun n => unitPerimeter (ρ n)) atTop atTop := by
  have h : Tendsto (fun r : ℝ => (2 / Real.pi ^ 2) * r * Real.log r) atTop atTop :=
    (tendsto_id.const_mul_atTop (by positivity)).atTop_mul_atTop₀ Real.tendsto_log_atTop
  exact h.comp hρ

section
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}

theorem Traced.per_tendsto (H : Traced ρ G x h s X view σ) (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun n => ((G n).trace.perimeter : ℝ)) atTop atTop := by
  refine (H.size.pos_mul_atTop H.size_pos (unit_tendsto hρ)).congr' ?_
  filter_upwards [(unit_tendsto hρ).eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- The curve of the aperture of a jump, in the order of the slots of the detached disk. -/
def turnCurve (view : ℂ → ST1.Sphere) (c : S05.PinchDisk S05.D) (t : ℝ) : ST1.Sphere :=
  view (c.image ((if S48.forward c then t else 1 - t) * c.perimeter))

theorem Traced.follows_kid (H : Traced ρ G x h s X view σ) (hρ : Tendsto ρ atTop atTop) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : X.piece j = some c) : Follows (fun n => (G n).child (σ j n)) h (turnCurve view c) := by
  obtain ⟨-, -, -, -, -, hg, -, -, -, hp, -⟩ := H.geometry
  have hJ := piece_jordan hg hc
  obtain ⟨hD, hS, -⟩ := H.kid j c hc
  have hm : MapsTo (X.map j) (closedBall 0 1) (closedBall 0 1) := ext_maps (hp j c hc).2.1
  have hin : ∀ a ∈ Icc 0 c.perimeter, ∃ u ∈ sphere (0:ℂ) 1, X.map j u = c.image a := fun a ha => by
    have : c.image a ∈ X.map j '' sphere 0 1 := hS ▸ mem_image_of_mem _ ha
    exact this
  have hpar : ∀ t ∈ Icc (0:ℝ) 1, (if S48.forward c then t else 1 - t) * c.perimeter ∈ Icc 0 c.perimeter := fun t ht => by
    have h0 := hJ.1
    split_ifs
    · exact ⟨mul_nonneg ht.1 h0.le, by nlinarith [ht.2]⟩
    · exact ⟨mul_nonneg (by linarith [ht.2]) h0.le, by nlinarith [ht.1]⟩
  have hf : Tendsto (fun n => (((G n).child (σ j n)).filling.1 : ℝ) / (G n).trace.perimeter) atTop (𝓝 c.perimeter) :=
    Metric.tendsto_nhds.2 fun ε hε => (H.jump j c hc ε hε).mono fun n hn => hn.2.2.1
  refine ⟨?_, ?_, ?_, fun ε hε => (H.jump j c hc ε hε).mono fun n hn => hn.2.2.2⟩
  · have h1 : ContinuousOn (fun t : ℝ => (if S48.forward c then t else 1 - t) * c.perimeter) (Icc 0 1) := by
      split_ifs <;> fun_prop
    refine H.disc.cont.comp (hJ.2.1.comp h1 hpar) fun t ht => ?_
    obtain ⟨u, hu, he⟩ := hin _ (hpar t ht)
    change c.image _ ∈ _
    rw [← he]; exact hm (sphere_subset_closedBall hu)
  · intro a ha b hb he
    obtain ⟨u, hu, hu'⟩ := hin _ (hpar a ha)
    obtain ⟨v, hv, hv'⟩ := hin _ (hpar b hb)
    have h1 : view (X.map j u) = view (X.map j v) := by rw [hu', hv']; exact he
    have h2 : u = v := hD.inj (sphere_subset_closedBall hu) (sphere_subset_closedBall hv) h1
    have h3 : c.image ((if S48.forward c then a else 1 - a) * c.perimeter) = c.image ((if S48.forward c then b else 1 - b) * c.perimeter) := by
      rw [← hu', ← hv', h2]
    -- a simple closed curve
    have key : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, c.image (p * c.perimeter) = c.image (q * c.perimeter) → |p - q| = 0 ∨ |p - q| = 1 := by
      intro p hp q hq hpq
      have h0 := hJ.1
      have red1 : ∀ r ∈ Icc (0:ℝ) 1, ∃ r' ∈ Ico (0:ℝ) 1, c.image (r' * c.perimeter) = c.image (r * c.perimeter) ∧ (r' = r ∨ r' = 0 ∧ r = 1) := by
        intro r hr
        rcases eq_or_lt_of_le hr.2 with h4 | h4
        · exact ⟨0, ⟨le_rfl, one_pos⟩, by rw [h4, zero_mul, one_mul, hJ.2.2.1], .inr ⟨rfl, h4⟩⟩
        · exact ⟨r, ⟨hr.1, h4⟩, rfl, .inl rfl⟩
      obtain ⟨p', hp', e1, c1⟩ := red1 p hp
      obtain ⟨q', hq', e2, c2⟩ := red1 q hq
      have h5 := hJ.2.2.2 (show p' * c.perimeter ∈ Ico 0 c.perimeter from ⟨mul_nonneg hp'.1 h0.le, by nlinarith [hp'.2]⟩)
        (show q' * c.perimeter ∈ Ico 0 c.perimeter from ⟨mul_nonneg hq'.1 h0.le, by nlinarith [hq'.2]⟩) (by rw [e1, e2, hpq])
      have h6 : p' = q' := mul_right_cancel₀ h0.ne' h5
      rcases c1 with rfl | ⟨rfl, rfl⟩ <;> rcases c2 with rfl | ⟨h7, rfl⟩
      · left; rw [h6]; simp
      · right; rw [h6, h7]; norm_num
      · right; rw [← h6]; norm_num
      · left; norm_num
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, (if S48.forward c then t else 1 - t) ∈ Icc (0:ℝ) 1 := fun t ht => by
      split_ifs
      · exact ht
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h4 := key _ (hmem a ha) _ (hmem b hb) h3
    split_ifs at h4
    · exact h4
    · rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg] at h4; exact h4
  · refine (hf.pos_mul_atTop hJ.1 (H.per_tendsto hρ)).congr' ?_
    filter_upwards [(H.per_tendsto hρ).eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'

theorem Traced.follows_whole (H : Traced ρ G x h s X view σ) (hρ : Tendsto ρ atTop atTop)
    (hper : ∀ n, ((G n).state 0).filling.1 = (G n).trace.perimeter) :
    Follows (fun n => (G n).state 0) h (fun t => view (X.disk.label t)) := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := H.geometry
  have hr : X.disk.1.2 ∈ S04.boundaryCircle := by simpa [S04.boundaryCircle] using h1
  have hmem : ∀ t, X.disk.label t ∈ closedBall (0:ℂ) 1 := fun t => by
    have h3 : ‖X.disk.label t‖ = 1 := P91.label_mem _ hr t
    exact mem_closedBall_zero_iff.2 h3.le
  refine ⟨?_, ?_, ?_, fun ε hε => ?_⟩
  · exact H.disc.cont.comp (P91.label_cont one_pos h2 hr).continuousOn fun t _ => hmem t
  · intro a ha b hb he
    obtain ⟨m, hm⟩ := P114.label_eq_int one_pos h2 hr (H.disc.inj (hmem a) (hmem b) he)
    have h3 : |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [hm] at h3 ⊢
    have h4 : |m| ≤ 1 := by exact_mod_cast h3
    have h5 : |m| = 0 ∨ |m| = 1 := by have := abs_nonneg m; omega
    rcases h5 with h5 | h5
    · left; exact_mod_cast h5
    · right; exact_mod_cast h5
  · simpa only [hper] using H.per_tendsto hρ
  · simpa only [hper] using H.rim ε hε

end

section Shape
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {D : ∀ n, EmbeddedDisk (M n)} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere}

theorem Follows.longRim {γ : ℝ → ST1.Sphere} (H : Follows D h γ) : ∃ c > 0, ∀ᶠ n in atTop, LongRim (D n) (h n) c := by
  obtain ⟨c, hc, h1⟩ := H.apart (κ := 1/16) (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h1, H.size.eventually_ge_atTop 16] with n h2 h3 m
  set q := (D n).filling.1 with hq
  have hq16 : 16 ≤ q := by exact_mod_cast h3
  have hm := Nat.mod_lt m (by omega : 0 < q)
  have hj := Nat.mod_lt (m + q/8) (by omega : 0 < q)
  have hv : (m + q/8) % q = m % q + q/8 ∨ (m + q/8) % q + q = m % q + q/8 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : q/8 < q)]
    rcases lt_or_ge (m % q + q/8) q with h4 | h4
    · left; exact Nat.mod_eq_of_lt h4
    · right; rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)]; omega
  have h8 : (q:ℝ)/16 ≤ ((q/8 : ℕ) : ℝ) ∧ ((q/8 : ℕ) : ℝ) ≤ q/8 := by
    have h9 : q ≤ 8 * (q/8) + 7 := by omega
    have h9' : (q:ℝ) ≤ 8 * ((q/8 : ℕ) : ℝ) + 7 := by exact_mod_cast h9
    have h10 : 8 * (q/8) ≤ q := Nat.mul_div_le q 8
    have h10' : 8 * ((q/8 : ℕ) : ℝ) ≤ q := by exact_mod_cast h10
    constructor <;> linarith
  obtain ⟨p, hp⟩ := slotTrace_nonempty (D n) ((m + 0) % q)
  obtain ⟨p', hp'⟩ := slotTrace_nonempty (D n) ((m + q/8) % q)
  refine ⟨0, q/8, Nat.zero_le _, le_rfl, p, hp, p', hp', ?_⟩
  have habs : 1/16 * (q:ℝ) ≤ |((m + 0) % q : ℕ) - (((m + q/8) % q : ℕ) : ℝ)| ∧
      |((m + 0) % q : ℕ) - (((m + q/8) % q : ℕ) : ℝ)| ≤ (1 - 1/16) * q := by
    rw [Nat.add_zero]
    rcases hv with h4 | h4
    · have h5 : (((m + q/8) % q : ℕ) : ℝ) = (m % q : ℕ) + ((q/8 : ℕ) : ℝ) := by exact_mod_cast h4
      rw [h5, show ((m % q : ℕ) : ℝ) - ((m % q : ℕ) + ((q/8 : ℕ) : ℝ)) = -((q/8 : ℕ) : ℝ) by ring, abs_neg, abs_of_nonneg (by positivity)]
      constructor <;> linarith
    · have h5 : (((m + q/8) % q : ℕ) : ℝ) + q = (m % q : ℕ) + ((q/8 : ℕ) : ℝ) := by exact_mod_cast h4
      rw [show ((m % q : ℕ) : ℝ) - (((m + q/8) % q : ℕ) : ℝ) = q - ((q/8 : ℕ) : ℝ) by linarith, abs_of_nonneg (by linarith)]
      constructor <;> linarith
  exact h2 _ (Nat.mod_lt _ (by omega)) _ hj habs.1 habs.2 p hp p' hp'

theorem Disc.wide {ψ : ℂ → ST1.Sphere} (H : Disc (fun n => (D n).cell) h ψ) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ᶠ n in atTop, Wide (D n) (h n) c δ := by
  obtain ⟨δ, hδ, h1⟩ := H.avoid (half_pos hc)
  refine ⟨δ, hδ, h1.mono fun n h2 S A B hS hA hB cA cB hSδ hA2 hB2 => ?_⟩
  have pick : ∀ (y : ST1.Sphere) (E : Set _), (∃ p ∈ E, ∃ q ∈ E, c ≤ dist (h n p) (h n q)) → ∃ p ∈ E, c/2 ≤ dist (h n p) y := by
    rintro y E ⟨p, hp, q, hq, hpq⟩
    by_contra hcon
    push Not at hcon
    have := dist_triangle_right (h n p) (h n q) y
    linarith [hcon p hp, hcon q hq]
  obtain ⟨s, hs, hsS⟩ : ∃ s ∈ (D n).cell, S.Nonempty → s ∈ S := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · obtain ⟨a, ha⟩ := cA.nonempty; exact ⟨a, hA ha, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨s, hS hs, fun _ => hs⟩
  obtain ⟨a, ha, ha'⟩ := pick (h n s) A hA2
  obtain ⟨b, hb, hb'⟩ := pick (h n s) B hB2
  obtain ⟨T, hT, hT1, haT, hbT, hT2⟩ := h2 a (hA ha) b (hB hb) s hs ha' hb'
  refine ⟨T, fun p hp => ⟨hT hp, fun hpS => ?_⟩, hT1, ⟨a, haT, ha⟩, ⟨b, hbT, hb⟩⟩
  have := hSδ _ (mem_image_of_mem _ hpS) _ (mem_image_of_mem _ (hsS ⟨p, hpS⟩))
  linarith [hT2 p hp]
end Shape

end CriticalFK.P1491
