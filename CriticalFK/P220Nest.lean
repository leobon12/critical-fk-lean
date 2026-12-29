import CriticalFK.P220Nice
import CriticalFK.P220Circle
import CriticalFK.P202Separate
import InteractingSLE.WangWu.ChamberJordan

/-! The closed disks which the ordinary walls bound in the plane: planar charts, finitely many
large ones, one around every compact set, small ones in every open set. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S10 P209 P202

theorem pt_cont : Continuous pt := OnePoint.continuous_coe
theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

/-- The other side. -/
def opp : Side → Side
  | .left => .right
  | .right => .left

theorem opp_sides {W : Wall} (hW : W.Valid) (s : Side) :
    TwoSides W.loop.trace (W.side s) (W.side (opp s)) := by
  cases s
  · exact wall_sides hW
  · exact (wall_sides hW).symm

/-- The side `s` of the ordinary wall `W` is a disk in the plane. -/
def IsDisk (S : WallSystem) (W : Wall) (s : Side) : Prop := Occurs S W ∧ pole ∉ W.side s

/-- The closed disk in the plane. -/
def disk (W : Wall) (s : Side) : Set ℂ := pt ⁻¹' (W.side s ∪ W.loop.trace)

/-- A planar chart of a disk of a wall. -/
theorem exists_chart {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (hs : pole ∉ W.side s) : ∃ Φ : ℂ ≃ₜ ℂ,
      (∀ z, ‖Φ.symm z‖ < 1 ↔ pt z ∈ W.side s) ∧ (∀ z, ‖Φ.symm z‖ = 1 ↔ pt z ∈ W.loop.trace) := by
  have hJ := P39.planeTrace_jordan hW.1 hp
  have h1 := twoSides_plane hJ
  have e : pt '' P39.planeTrace W.loop = W.loop.trace := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      cases y using OnePoint.rec with
      | infty => exact (hp hy).elim
      | coe z => exact ⟨z, hy, rfl⟩
  rw [e] at h1
  have h2 : W.side s = pt '' InteractingSLE.WangWu.jordanIn (P39.planeTrace W.loop) := by
    rcases twoSides_unique (opp_sides hW s) h1 with h | h
    · exact h.1
    · exact absurd (h.1 ▸ mem_insert _ _) hs
  obtain ⟨Φ, hs1, hs2⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
  have hmem : ∀ (A : Set ℂ) z, Φ.symm z ∈ A ↔ z ∈ Φ '' A := fun A z =>
    ⟨fun h => ⟨_, h, Φ.apply_symm_apply z⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  refine ⟨Φ, fun z => ?_, fun z => ?_⟩
  · rw [← mem_ball_zero_iff, hmem, hs2, h2]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, he⟩ => pt_inj he ▸ hw⟩
  · rw [← mem_sphere_zero_iff_norm, hmem, hs1]; rfl

variable {p : Bool} {S : WallSystem}

theorem disk_image {W : Wall} {s : Side} {Φ : ℂ ≃ₜ ℂ} (h1 : ∀ z, ‖Φ.symm z‖ < 1 ↔ pt z ∈ W.side s)
    (h2 : ∀ z, ‖Φ.symm z‖ = 1 ↔ pt z ∈ W.loop.trace) : disk W s = Φ '' closedBall 0 1 := by
  ext z
  have : z ∈ Φ '' closedBall 0 1 ↔ ‖Φ.symm z‖ ≤ 1 :=
    ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, mem_disk⟩
  rw [this, le_iff_lt_or_eq, h1, h2]; rfl

theorem disk_compact {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (hs : pole ∉ W.side s) : IsCompact (disk W s) := by
  obtain ⟨Φ, h1, h2⟩ := exists_chart hW hp hs
  rw [disk_image h1 h2]; exact (isCompact_closedBall _ _).image Φ.continuous

theorem disk_jordan {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (hs : pole ∉ W.side s) : IsJordanWindow (sideWindow W s) := by
  have hb : Bornology.IsBounded (points (sideWindow W s)) := by
    rw [points_sideWindow hW s]
    exact (disk_compact hW hp hs).isBounded.subset fun z hz => Or.inl hz
  have he : onSphere (sideWindow W s) = W.side s := by
    show pt '' points (sideWindow W s) = _
    rw [points_sideWindow hW s]
    ext x
    refine ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hx => ?_⟩
    cases x using OnePoint.rec with
    | infty => exact (hs hx).elim
    | coe z => exact ⟨z, hx, rfl⟩
  refine ⟨?_, hb⟩
  rw [he]; exact ⟨_, P205.sideChart_spec hW s⟩

/-- The complement of a planar ball on the sphere. -/
theorem compl_ball_connected (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (pt '' closedBall c r)ᶜ := by
  let f : Sph ≃ₜ Sph := (Homeomorph.addRight c).onePointCongr
  have hf : ∀ z, f (pt z) = pt (z + c) := fun z => rfl
  have hfp : f pole = pole := rfl
  have e : (pt '' closedBall c r)ᶜ = f '' insert pole (pt '' {w : ℂ | r < ‖w‖}) := by
    ext x
    cases x using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => ⟨pole, mem_insert _ _, hfp⟩, fun _ => ?_⟩
      rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    | coe w =>
      constructor
      · intro h
        refine ⟨pt (w - c), mem_insert_of_mem _ ⟨w - c, ?_, rfl⟩, by rw [hf, sub_add_cancel]; rfl⟩
        by_contra hlt
        exact h ⟨w, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 hlt, rfl⟩
      · rintro ⟨y, hy | ⟨u, hu, rfl⟩, hyw⟩ ⟨v, hv, hvw⟩
        · rw [hy, hfp] at hyw; exact OnePoint.coe_ne_infty w hyw.symm
        · rw [hf] at hyw
          have h1 : u + c = v := pt_inj (hyw.trans hvw.symm)
          rw [mem_closedBall, dist_eq_norm, ← h1, add_sub_cancel_right] at hv
          exact absurd hu (not_lt.2 hv)
  rw [e]
  refine IsPreconnected.image ?_ _ f.continuous.continuousOn
  refine ((MoT.Pf.S23_T1.isPreconnected_norm_gt hr).image pt
    hcoe.continuous.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset ?_ subset_closure)
  refine mem_closure_iff.2 fun O hO hpO => ?_
  obtain ⟨m, hm⟩ := exists_far hO hpO
  obtain ⟨k, hk⟩ := exists_nat_gt (max (m : ℝ) r)
  have hk1 : (m : ℝ) ≤ ‖((k : ℕ) : ℂ)‖ := by simpa using ((le_max_left _ _).trans hk.le)
  have hk2 : r < ‖((k : ℕ) : ℂ)‖ := by simpa using ((le_max_right _ _).trans_lt hk)
  exact ⟨pt (k : ℂ), hm hk1, ⟨_, hk2, rfl⟩⟩

/-- A disk lies in every ball which contains its rim. -/
theorem disk_fill {W : Wall} (hW : W.Valid) {s : Side} (hs : pole ∉ W.side s) {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : pt ⁻¹' W.loop.trace ⊆ closedBall c r) (hp : pole ∉ W.loop.trace) :
    disk W s ⊆ closedBall c r := by
  have hsub : W.loop.trace ⊆ pt '' closedBall c r := fun x hx => by
    cases x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z => exact ⟨z, h hx, rfl⟩
  have hpc : pole ∈ (pt '' closedBall c r)ᶜ := by
    rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
  have hpo : pole ∈ W.side (opp s) := by
    have : pole ∈ W.side s ∪ W.side (opp s) := by rw [(opp_sides hW s).union]; exact hp
    exact this.resolve_left hs
  have h1 := sub_side hW (compl_ball_connected c hr)
    (disjoint_compl_left.mono_right hsub) ⟨_, hpc, hpo⟩
  rintro z (hz | hz)
  · by_contra hzn
    refine (opp_sides hW s).disj.le_bot ⟨hz, h1 ?_⟩
    rintro ⟨w, hw, he⟩; exact hzn (pt_inj he ▸ hw)
  · exact h hz

/-- Only finitely many disks in a compact set are large. -/
theorem large_finite (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    {n | ∃ W s, S n = some W ∧ pole ∉ W.side s ∧ disk W s ⊆ K ∧ ε ≤ diam (disk W s)}.Finite := by
  have hemb : IsOpenEmbedding pt := hcoe
  -- a set in `K` which is small on the sphere is small in the plane
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist (pt x : ST3.Sphere) (pt y) < δ →
      dist x y < ε / 4 := by
    by_contra hcon
    push Not at hcon
    choose! x hx y hy hd hfar using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨a, ha, φ, hφ, hxa⟩ := hK.tendsto_subseq hx
    obtain ⟨b, hb, ψ, hψ, hyb⟩ := hK.tendsto_subseq fun n => hy (φ n)
    have hxa' := hxa.comp hψ.tendsto_atTop
    have h1 : Tendsto (fun n => dist (pt (x (φ (ψ n))) : ST3.Sphere) (pt (y (φ (ψ n))))) atTop
        (𝓝 (dist (pt a : ST3.Sphere) (pt b))) :=
      ((pt_cont.tendsto a).comp hxa').dist ((pt_cont.tendsto b).comp hyb)
    have h2 : Tendsto (fun n => dist (pt (x (φ (ψ n))) : ST3.Sphere) (pt (y (φ (ψ n))))) atTop
        (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hd _).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hab : a = b := pt_inj (dist_eq_zero.1 (tendsto_nhds_unique h1 h2))
    have h3 := ge_of_tendsto' (hxa'.dist hyb) fun n => hfar (φ (ψ n))
    rw [hab, dist_self] at h3
    linarith
  refine (hS.2.2.1 δ hδ).subset ?_
  rintro n ⟨W, s, hn, hs, hWK, hdiam⟩
  refine ⟨W, hn, not_lt.1 fun hlt => ?_⟩
  have hW := valid_of hS ⟨n, hn⟩
  have hpW := hp W ⟨n, hn⟩
  obtain ⟨x, hx⟩ := (trace_connected hW).nonempty
  cases x using OnePoint.rec with
  | infty => exact (hpW hx).elim
  | coe x =>
    have h1 : disk W s ⊆ closedBall x (ε / 4) := by
      refine disk_fill hW hs (by positivity) (fun y hy => ?_) hpW
      refine (hKδ y (hWK (Or.inr hy)) x (hWK (Or.inr hx)) ?_).le
      exact (dist_le_diam_of_mem (P39.traceCompact W.loop).isCompact.isBounded hy hx).trans_lt hlt
    have h2 := (diam_mono h1 isBounded_closedBall).trans (diam_closedBall (by positivity))
    linarith

end CriticalFK.P220
