import CriticalFK.P2187Main

/-! P2187: the cases of the induction which start from nothing: root, full, source, target, least lengths, slices of rings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P2110
open P965 (IsCut rimLen sourceAt targetAt innerBefore)
open P1153 (path)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω]

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address} {l : Loc}
include E

theorem root (H : Often x h ω u .root A l) : ∃ b V, Placed x h ω u .root A l b V := by
  obtain rfl : l = .rim := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; rfl
  obtain ⟨b, hf⟩ := E.called (A := A) (H.mono fun j ⟨y, hy⟩ => by cases hy; assumption)
  refine ⟨b, 0, hf, .root (E.node b), fun ε hε => .of_forall fun j y hy => ?_, fun _ => ⟨⟨le_rfl, (E.perim_pos b).le⟩, fun _ _ => zero_mem _⟩, fun hn => absurd rfl hn⟩
  cases hy; simpa using hε.le

theorem full (H : Often x h ω u .full A l) : ∃ b V, Placed x h ω u .full A l b V := by
  obtain rfl : l = .rim := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; rfl
  obtain ⟨b, hf⟩ := E.called (A := A) (H.mono fun j ⟨y, hy⟩ => by cases hy; assumption)
  refine ⟨b, _, hf, .full (E.node b), fun ε hε => (ev_of (E.rim_lim hf) hε).mono fun j hj y hy => ?_, fun _ => ⟨⟨(E.perim_pos b).le, le_rfl⟩, fun _ _ => E.known_perim b⟩, fun hn => absurd rfl hn⟩
  cases hy; exact hj

theorem src_mem (b) : P2114.srcOf (nd (surfaceInput x ω) b) ∈ Icc 0 (perimOf (nd (surfaceInput x ω) b)) := by
  have hP := E.perim_pos b
  have h1 : sourceOf (nd (surfaceInput x ω) b) ∈ Icc (0:ℝ) 1 := by
    rcases P2185.source_or E.fit.sam.typ b with h1 | h1
    · rw [show sourceOf (nd (surfaceInput x ω) b) = 0 from h1]; exact ⟨le_rfl, zero_le_one⟩
    · have h2 := (E.fit.sam.typ.keyed b).seed
      exact (show sourceOf (nd (surfaceInput x ω) b) = _ from h1) ▸ ⟨h2.1.le, h2.2.le⟩
  exact ⟨mul_nonneg h1.1 hP.le, mul_le_of_le_one_left hP.le h1.2⟩

theorem source (H : Often x h ω u .source A l) : ∃ b V, Placed x h ω u .source A l b V := by
  obtain rfl : l = .rim := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; rfl
  obtain ⟨b, hf⟩ : ∃ b, P873.Follows x.primary ω A b := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; exact E.explored (by assumption)
  refine ⟨b, _, hf, .source (E.node b), fun ε hε => (ev_of (E.source_lim hf) hε).mono fun j hj y hy => ?_, fun _ => ⟨E.src_mem b, fun _ _ => mul_mem (E.known_source b) (E.known_perim b)⟩, fun hn => absurd rfl hn⟩
  cases hy; exact hj

theorem target (H : Often x h ω u .target A l) : ∃ b V, Placed x h ω u .target A l b V := by
  obtain rfl : l = .rim := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; rfl
  obtain ⟨b, hf⟩ : ∃ b, P873.Follows x.primary ω A b := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; exact E.explored (by assumption)
  refine ⟨b, _, hf, .target (E.node b), fun ε hε => (ev_of (E.target_lim hf) hε).mono fun j hj y hy => ?_, fun _ => ⟨Ioo_subset_Icc_self (E.aim_mem b), fun hn => absurd rfl hn⟩, fun hn => absurd rfl hn⟩
  cases hy; exact hj

theorem loose (H : Often x h ω u .loose A l) : ∃ b V, Placed x h ω u .loose A l b V := by
  obtain rfl : l = .rim := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; rfl
  obtain ⟨b, hf⟩ := E.called (A := A) (H.mono fun j ⟨y, hy⟩ => by
    cases hy with
    | loose h1 =>
      have h2 := h1.2
      unfold P866.freshAt at h2
      rw [Option.isSome_iff_ne_none]
      intro h3
      have h4 : mosaicCaller (stages x h (ω,u) j).x A = none := h3
      rw [h4] at h2; cases h2)
  refine ⟨b, _, hf, .loose (E.node b), fun ε hε => (ev_of (E.target_lim hf) hε).mono fun j hj y hy => ?_, fun _ => ⟨Ioo_subset_Icc_self (E.aim_mem b), fun _ hn => absurd rfl hn⟩, fun hn => absurd rfl hn⟩
  cases hy; exact hj

theorem low {s t₁ t₂ t₃} (H : Often x h ω u (.low s t₁ t₂ t₃) A l) : ∃ b V, Placed x h ω u (.low s t₁ t₂ t₃) A l b V := by
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  have key : l = .side s t₃ ∧ (stages x h (ω,u) j₀).Explored A ∧ (stages x h (ω,u) j₀).IsTick A t₁ ∧ (stages x h (ω,u) j₀).IsTick A t₂ ∧ (stages x h (ω,u) j₀).IsTick A t₃ := by
    cases hy₀ with | low a1 a2 a3 a4 => exact ⟨rfl, a1, a2, a3, a4⟩
  obtain ⟨rfl, a1, a2, a3, a4⟩ := key
  obtain ⟨b, hf⟩ := E.explored a1
  obtain ⟨T₁, b1, c1, d1⟩ := E.tick hf a2
  obtain ⟨T₂, b2, c2, d2⟩ := E.tick hf a3
  obtain ⟨T₃, b3, c3, d3⟩ := E.tick hf a4
  have o1 := E.order hf b1 b3 ((H.and_eventually (d1.and d3)).mono fun j ⟨⟨y, hy⟩, q1, q2⟩ => by
    cases hy with | low _ _ _ _ a5 a6 => rwa [q1, q2] at a5)
  have o2 := E.order hf b3 b2 ((H.and_eventually (d3.and d2)).mono fun j ⟨⟨y, hy⟩, q1, q2⟩ => by
    cases hy with | low _ _ _ _ a5 a6 => rwa [q1, q2] at a6)
  refine ⟨b, _, hf, .low (E.node b) c1 c2 c3 o1 o2, fun ε hε => ?_, fun hn => (by cases hn), fun _ n => known_low b n s T₁ T₂⟩
  filter_upwards [ev_of (E.low_lim hf s b1 b2) hε, d1, d2] with j q1 q2 q3 y hy
  cases hy
  rw [q2, q3]
  push_cast
  exact q1

theorem slices_ {i e} (H : Often x h ω u (.slice i e) A l) : ∃ b V, Placed x h ω u (.slice i e) A l b V := by
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  obtain ⟨r, hr, hc, rfl, hj⟩ : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true ∧ r.address = A ∧ r.isJump = true := by
    cases hy₀ with | slice a1 a2 a3 => 
      obtain ⟨r', b1, b2, b3⟩ := a3
      cases a1.symm.trans b1
      exact ⟨_, a1, a2, b2, b3⟩
  obtain ⟨b, hf⟩ := E.owner hr
  obtain ⟨f, n, s, τ, L, F⟩ := E.kid hr hj hf
  have hl : l = .side s (.last i) ∧ f = true := by
    obtain ⟨j, ⟨y, hy⟩, q⟩ := (H.and_eventually (F.face 1 one_pos)).exists
    cases hy with | slice a1 a2 a3 a4 a5 =>
      obtain ⟨b1, rfl, -⟩ := q _ _ _ _ a4 a5
      exact ⟨rfl, b1⟩
  obtain ⟨rfl, rfl⟩ := hl
  have hF := E.frac hr hc e
  refine ⟨b, _, hf, .slice hc (E.node b) F.picked F.kid hF.1, fun ε hε => ?_, fun hn => (by cases hn), fun _ m => ?_⟩
  · filter_upwards [F.face (ε/4) (by positivity), F.before (ε/4) (by positivity), E.slice hr hc hf F e (ε/4) (by positivity)] with j q1 q2 q3 y hy
    generalize hly : Loc.side s (.last i) = l at hy
    cases hy with | slice a1 a2 a3 a4 a5 =>
      cases hly
      have b1 := (q1 _ _ _ _ a4 a5).2.2.1
      have b2 := q2 _ _ a4
      have b3 := (q3 _ _ _ _ a4 a5).1
      have hh := F.height
      simp only [ite_true] at hh
      push_cast
      rw [hh, sub_div, add_div]
      change |((_ : ℝ) / x.primary.scale j + _ / x.primary.scale j - _ / x.primary.scale j) - _| ≤ _
      rw [abs_le] at b1 b2 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  · have h1 := known_jump F s true m
    have h2 := known_jump F s false m
    have h3 : L = valAt (path (nd (surfaceInput x ω) b)) s (τ, true) - valAt (path (nd (surfaceInput x ω) b)) s (τ, false) := by
      have hh := F.height
      simp only [ite_true] at hh
      change L = sideVal _ s τ - _
      linarith
    exact sub_mem h1 (mul_mem (known_time _ _) (h3 ▸ sub_mem h1 h2))

theorem inside {i e} (H : Often x h ω u (.inside i e) A l) : ∃ b V, Placed x h ω u (.inside i e) A l b V := by
  obtain rfl : l = .rim := by obtain ⟨j, y, hy⟩ := H.exists; cases hy; rfl
  have key : ∀ {j y}, Reads (stages x h (ω,u) j) (.inside i e) A .rim y → ∃ r z e' s runs, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true ∧ r.isJump = true ∧
      P965.BornAt (x.primary.finite j ω) (x.primary.scale j) h u r.address A i z e' ∧ e'.step = .face s runs ∧
      y = if s = .left then (runs.sum : ℤ) - innerBefore (facePanel (x.primary.finite j ω).2.1 z e') ((stages x h (ω,u) j).slice i e) else innerBefore (facePanel (x.primary.finite j ω).2.1 z e') ((stages x h (ω,u) j).slice i e) := fun {j y} hy => by
    cases hy with | inside a1 a2 a3 a4 a5 =>
      obtain ⟨r', b1, rfl, b3⟩ := a3
      cases a1.symm.trans b1
      exact ⟨_, _, _, _, _, a1, a2, b3, a4, a5, rfl⟩
  obtain ⟨r, hr, hc, hj⟩ : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true ∧ r.isJump = true := by
    obtain ⟨j₀, y₀, hy₀⟩ := H.exists
    obtain ⟨r, _, _, _, _, a1, a2, a3, -⟩ := key hy₀
    exact ⟨r, a1, a2, a3⟩
  obtain ⟨b, hf⟩ := E.owner hr
  obtain ⟨f, n, s, τ, L, F⟩ := E.kid hr hj hf
  obtain rfl : f = true := by
    obtain ⟨j, ⟨y, hy⟩, q⟩ := (H.and_eventually (F.face 1 one_pos)).exists
    obtain ⟨r', z, e', s', runs, a1, a2, a3, a4, a5, -⟩ := key hy
    cases hr.symm.trans a1
    exact (q _ _ _ _ a4.1 a5).1
  have hf' := E.child_name F (A' := A) (H.mono fun j ⟨y, hy⟩ => by
    obtain ⟨r', z, e', s', runs, a1, a2, a3, a4, a5, -⟩ := key hy
    cases hr.symm.trans a1
    exact ⟨z, e', a4⟩)
  obtain ⟨hF, c0, c1⟩ := E.frac hr hc e
  have hL := E.kid_perim F
  have hp := F.pos
  refine ⟨_, _, hf', .inside hc F.picked F.kid hF, fun ε hε => ?_, fun _ => ⟨?_, fun _ _ => ?_⟩, fun hn => absurd rfl hn⟩
  · filter_upwards [F.face (ε/4) (by positivity), E.slice hr hc hf F e (ε/4) (by positivity)] with j q1 q2 y hy
    obtain ⟨r', z, e', s', runs, a1, a2, a3, a4, a5, rfl⟩ := key hy
    cases hr.symm.trans a1
    obtain ⟨-, rfl, -, b1⟩ := q1 _ _ _ _ a4.1 a5
    have b2 := (q2 _ _ _ _ a4.1 a5).2
    cases s' <;> simp only [ite_true, reduceCtorEq, ite_false, onRing]
    · have b3 : ∀ a a' P c : ℝ, |a / P - L| ≤ ε/4 → |a' / P - c * L| ≤ ε/4 → |(a - a') / P - (1 - c) * L| ≤ ε := fun a a' P c k1 k2 => by
        rw [sub_div, sub_mul, one_mul]
        rw [abs_le] at k1 k2 ⊢
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact b3 _ _ _ _ b1 b2
    · rw [Int.cast_natCast]
      exact b2.trans (by linarith)
  · rw [hL]
    cases s
    · exact ⟨mul_nonneg (by linarith) hp.le, mul_le_of_le_one_left hp.le (by linarith)⟩
    · exact ⟨mul_nonneg c0 hp.le, mul_le_of_le_one_left hp.le c1⟩
  · have h1 := E.known_perim (P598.kid b n)
    rw [hL] at h1
    cases s
    · exact mul_mem (sub_mem (one_mem _) (known_time _ _)) h1
    · exact mul_mem (known_time _ _) h1

theorem blue {i e} (H : Often x h ω u (.blue i e) A l) : ∃ b V, Placed x h ω u (.blue i e) A l b V := by
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  obtain ⟨rfl, rfl, t, t', hr⟩ : l = .rim ∧ A = [] ∧ ∃ t t', (mosaicRequests h)[i]? = some (.central t t') := by
    cases hy₀ with | blue a1 => exact ⟨rfl, rfl, _, _, a1⟩
  obtain ⟨hF, c0, c1⟩ := E.frac hr rfl e
  have hp := E.perim_pos []
  refine ⟨_, _, (P873.follows_root _ _).1, .blue hr (E.node []) hF, fun ε hε => (ev_of (E.central hr e).1 hε).mono fun j hj y hy => ?_, fun _ => ⟨⟨mul_nonneg c0 hp.le, mul_le_of_le_one_left hp.le c1⟩, fun _ _ => mul_mem (known_time _ _) (E.known_perim _)⟩, fun hn => absurd rfl hn⟩
  cases hy; exact_mod_cast hj

theorem red {i e} (H : Often x h ω u (.red i e) A l) : ∃ b V, Placed x h ω u (.red i e) A l b V := by
  obtain ⟨j₀, y₀, hy₀⟩ := H.exists
  obtain ⟨rfl, rfl, t, t', hr⟩ : l = .rim ∧ A = [0] ∧ ∃ t t', (mosaicRequests h)[i]? = some (.central t t') := by
    cases hy₀ with | red a1 => exact ⟨rfl, rfl, _, _, a1⟩
  obtain ⟨hF, c0, c1⟩ := E.frac hr rfl e
  have hp := E.perim_pos [0]
  refine ⟨_, _, (P873.follows_root _ _).2, .red hr (E.node [0]) hF, fun ε hε => (ev_of (E.central hr e).2 hε).mono fun j hj y hy => ?_, fun _ => ⟨⟨mul_nonneg (by linarith) hp.le, mul_le_of_le_one_left hp.le (by linarith)⟩,
    fun _ _ => mul_mem (sub_mem (one_mem _) (known_time _ _)) (E.known_perim _)⟩, fun hn => absurd rfl hn⟩
  cases hy; push_cast; exact hj

end Env
end CriticalFK.P2187
