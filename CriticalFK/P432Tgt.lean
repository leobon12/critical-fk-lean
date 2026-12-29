import CriticalFK.P432Inst
import IGBlueprint.Lib.N11_4ShkStg

/-! P432, part 5 (geometry): the situation of `Q7_target` is a `Nest`, main theorem. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open IGBlueprint.Lib.N29_7Fin (Clock run_ofFun)
open CriticalFK.P431 (mv mv_inj inv_mv mv_inv mv_half mv_image mv_cont mv_chart mv_pole mv_one mv_real mv_zero mvH view_pole view_zero view_pt)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

/-- The inverse of `mv`: `z ↦ z/(1+z)`. -/
abbrev bv : SphereMap := targetMap 1

theorem bv_inj : Function.Injective bv := fun a b h => by rw [← mv_inv a, ← mv_inv b]; exact congrArg mv h
theorem bv_cont : Continuous bv := N33_1Fin.continuous_targetMap one_ne_zero
theorem bv_real {w : ℝ} (h : 1 + w ≠ 0) : bv (realPt w) = realPt (w / (1 + w)) := by
  have h1 : w / (1 + w) ≠ 1 := fun e => by rw [div_eq_one_iff_eq h] at e; linarith
  have h2 : mv (realPt (w / (1 + w))) = realPt w := by
    rw [mv_real h1]; congr 1
    have : 1 - w / (1 + w) = 1 / (1 + w) := by field_simp; ring
    rw [this]; field_simp
  rw [← h2]; exact inv_mv _
theorem bv_neg_one : bv (realPt (-1)) = pole := by rw [← mv_pole]; exact inv_mv _
theorem bv_half {z : Sph} : bv z ∈ half ↔ z ∈ half := by rw [← mv_half, mv_inv]
theorem bv_image : bv '' half = half :=
  Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact bv_half.2 hz) fun z hz => ⟨mv z, mv_half.2 hz, inv_mv z⟩

theorem bv_chart : ChordChart bv half (bv (pt 0)) (bv pole) := by
  refine ⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, ⟨fun z hz => bv_half.2 hz, bv_inj.injOn, bv_image.ge⟩, bv_cont.continuousOn, fun z hz _ => ?_⟩,
    bv_cont.continuousOn⟩, rfl, rfl⟩
  exact (N33_1FinBd.mob_target one_ne_zero).hol z (S13C0.pt_mem.1 hz)

theorem bv_comp {C : Set Sph} {U : Region} (h : IsComp (half \ mv '' C) U) : IsComp (half \ C) (bv '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  have e : bv '' (half \ mv '' C) = half \ C := by
    rw [image_sdiff bv_inj, bv_image, image_image]; congr 1
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; show bv (mv u) ∈ C; rwa [show bv (mv u) = u from inv_mv u]
    · intro hw; exact ⟨w, hw, inv_mv w⟩
  refine ⟨bv z, e ▸ mem_image_of_mem _ hz, ?_⟩
  rw [← e]
  exact mvH.symm.image_connectedComponentIn hz

theorem real_shore {s : Side} {x : ℝ} : realPt x ∈ shore s ↔ 0 ≤ s.sign * x := by
  have sg : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  constructor
  · intro h
    rcases shore_cases h with h | ⟨a, ha, h⟩
    · exact absurd h (real_ne_pole x)
    · rw [real_inj h]; exact ha
  · intro h
    rcases h.eq_or_lt with h | h
    · have : x = 0 := by
        have : s.sign * (s.sign * x) = 0 := by rw [← h, mul_zero]
        rwa [← mul_assoc, sg, one_mul] at this
      rw [this]; exact Lib.N14_1.zero_mem_closure_ray s
    · exact ray_shore ⟨x, h, rfl⟩

/-- **The situation of `Q7_target`.** -/
structure Tgt (X c Z : Curve) (p : Piece) (v t t₂ : ℝ) : Prop where
  gX : Good X
  gc : Good c
  gZ : Good Z
  hp : Pc X .left p
  hv : 0 < v
  hm : p.F (realPt (-v)) = realPt (-1)
  ht : t ∈ Ioo (0 : ℝ) 1
  ht₂ : t₂ ∈ Ioo (0 : ℝ) 1
  e1 : X.run t = p.F pole
  e2 : X.part 0 t = (c.map mv).part 0 t₂
  e3 : (c.map mv).part t₂ 1 = Z.map (p.F ∘ S41.viewSphere v)
  off : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x > 0, Z.run r = realPt (-x) → 1 < x

/-- The chart of the piece as seen in the frame of `c`. -/
def Phi (p : Piece) (v : ℝ) : SphereMap := fun z => bv (p.F (S41.viewSphere v z))

namespace Tgt
variable {X c Z : Curve} {p : Piece} {v t t₂ : ℝ} (T : Tgt X c Z p v t t₂)
include T

/-- The outer bank of `p`. -/
theorem left_val {y : ℝ} (hy : 0 < y) : ∃ ρ : ℝ, 0 < ρ ∧ p.F (realPt (-y)) = realPt (-ρ) ∧ (y < v → ρ < 1) ∧ (v < y → 1 < ρ) ∧
    realPt (-ρ) ∉ X.trace := by
  obtain ⟨Y, my, hY⟩ := ray_run .left
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := out T.hp
  have hu : ∀ y > 0, p.u .left y ∈ Ioo (p.a .left) (p.b .left) := fun y hy => h6 ▸ mem_image_of_mem _ (show y ∈ Ioi (0 : ℝ) from hy)
  have hu' : ∀ y > 0, p.u .left y ∈ Ioo (0 : ℝ) 1 := fun y hy => ⟨h1.trans_lt (hu y hy).1, (hu y hy).2.trans_le h3⟩
  have key : ∀ y > 0, p.F (realPt (-y)) = realPt (-Y (p.u .left y)) := fun y hy => by
    have := h7 y hy
    rw [(hY _ (hu' y hy)).2] at this
    simpa [Side.sign] using this
  have hv1 : Y (p.u .left v) = 1 := by
    have := (key v T.hv).symm.trans T.hm
    have := real_inj this; linarith
  refine ⟨Y (p.u .left y), (hY _ (hu' y hy)).1, key y hy, fun h => ?_, fun h => ?_, ?_⟩
  · rw [← hv1]; exact my (hu' y hy) (hu' v T.hv) (h5 hy T.hv h)
  · rw [← hv1]; exact my (hu' v T.hv) (hu' y hy) (h5 T.hv hy h)
  · rw [← key y hy]
    have := (ray_iff (s := .left) T.gX (Ioo_subset_Icc_self (hu' y hy))).2 ⟨p, T.hp, hu y hy⟩
    rw [← h7 y hy] at this
    simpa [Side.sign] using this

theorem time_eq : p.b .right = t := by
  have h1 : X.run t = X.run (p.b .right) := T.e1.trans (inn T.hp).1.2.2
  exact (T.gX.1 ⟨T.ht.1.le, T.ht.2.le⟩ (S13G.time_b T.hp .right) h1).symm

/-- The end of the outer bank. -/
theorem end_val : ∃ ρ : ℝ, 1 < ρ ∧ p.F pole = realPt (-ρ) := by
  obtain ⟨Y, my, hY⟩ := ray_run .left
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := out T.hp
  have hu : p.u .left v ∈ Ioo (p.a .left) (p.b .left) := h6 ▸ mem_image_of_mem _ (show v ∈ Ioi (0 : ℝ) from T.hv)
  have hu' : p.u .left v ∈ Ioo (0 : ℝ) 1 := ⟨h1.trans_lt hu.1, hu.2.trans_le h3⟩
  have hv1 : Y (p.u .left v) = 1 := by
    have h8 := h7 v T.hv
    rw [(hY _ hu').2] at h8
    have h9 : p.F (realPt (-v)) = realPt (-Y (p.u .left v)) := by simpa [Side.sign] using h8
    have := real_inj (h9.symm.trans T.hm); linarith
  have hb : p.b .left ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu'.1.trans hu.2, h3.lt_of_ne fun h => ?_⟩
    have h8 : X.run t = X.run 1 := by
      rw [T.e1, (out T.hp).1.2.2, h, ray_one]; exact T.gX.2.2.1.symm
    have := T.gX.1 ⟨T.ht.1.le, T.ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h8
    exact T.ht.2.ne this
  refine ⟨Y (p.b .left), by rw [← hv1]; exact my hu' hb hu.2, ?_⟩
  rw [(out T.hp).1.2.2, (hY _ hb).2]; simp [Side.sign]

theorem phi_pole : Phi p v pole = pole := by
  unfold Phi; rw [view_pole, T.hm, bv_neg_one]

theorem phi_half {z : Sph} (hz : z ∈ half) : Phi p v z ∈ half := by
  refine bv_half.2 ((piece_sub T.hp) ((T.hp.2 .left).1.1.1.2.2.1.mapsTo ?_)).1
  rw [← view_image T.hv]; exact mem_image_of_mem _ hz

theorem phi_pos {x : ℝ} (hx : 0 < x) : ∃ y > 0, Phi p v (realPt x) = realPt y ∧ p.F (S41.viewSphere v (realPt x)) ∉ X.trace := by
  have h1 : 0 < v / x := div_pos T.hv hx
  obtain ⟨ρ, -, e, -, h2, h3⟩ := T.left_val (y := v + v / x) (by linarith [T.hv])
  have h2 := h2 (by linarith)
  have e' : p.F (S41.viewSphere v (realPt x)) = realPt (-ρ) := by rw [view_real hx.ne', ← e]; congr 2; ring
  refine ⟨-ρ / (1 + -ρ), div_pos_of_neg_of_neg (by linarith) (by linarith), ?_, e' ▸ h3⟩
  unfold Phi; rw [e', bv_real (by linarith)]

theorem phi_neg {x : ℝ} (hx : 1 < x) : ∃ y > 0, Phi p v (realPt (-x)) = realPt (-y) ∧ p.F (S41.viewSphere v (realPt (-x))) ∉ X.trace := by
  have h1 : v / x < v := div_lt_self T.hv hx
  have h0 : 0 < v / x := div_pos T.hv (by linarith)
  obtain ⟨ρ, h4, e, h2, -, h3⟩ := T.left_val (y := v - v / x) (by linarith)
  have h2 := h2 (by linarith)
  have e' : p.F (S41.viewSphere v (realPt (-x))) = realPt (-ρ) := by rw [view_real (by linarith), ← e]; congr 2; rw [div_neg]; ring
  refine ⟨ρ / (1 - ρ), div_pos h4 (by linarith), ?_, e' ▸ h3⟩
  unfold Phi; rw [e', bv_real (by linarith)]; congr 1; rw [neg_div]; rfl

theorem phi_zero : ∃ y > 1, Phi p v (pt 0) = realPt y := by
  obtain ⟨ρ, h1, e⟩ := T.end_val
  refine ⟨ρ / (ρ - 1), by rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; linarith, ?_⟩
  unfold Phi; rw [view_zero, e, bv_real (by linarith)]
  congr 1
  rw [show 1 + -ρ = -(ρ - 1) by ring, neg_div_neg_eq]

theorem phi_inj : InjOn (Phi p v) (closure half) := by
  have h1 : MapsTo (S41.viewSphere v) (closure half) (closure half) := fun z hz => closure_chart (view_chart T.hv) hz
  exact bv_inj.injOn.comp ((piece_inj T.gX T.hp).comp (view_inj T.hv).injOn h1) (mapsTo_univ _ _)

theorem phi_chart : ChordChart (Phi p v) (Phi p v '' half) (Phi p v (pt 0)) (Phi p v pole) := by
  have hsub : p.F '' half ⊆ half := by
    rw [(T.hp.2 .left).1.1.1.2.2.1.image_eq]; exact (piece_sub T.hp).trans sdiff_subset
  have h1 := S16C3A.chart_comp (T.hp.2 .left).1 (fun h => pole_not_half ((piece_sub T.hp) h).1) (view_chart T.hv) subset_rfl
  have h2 := S16C3A.chart_comp bv_chart pole_not_half h1 hsub
  have e : Phi p v '' half = bv '' (p.F '' half) := by
    conv_rhs => rw [← view_image T.hv]
    rw [image_image, image_image]; rfl
  exact ⟨e ▸ h2.1, rfl, rfl⟩

/-- **The situation of `Q7_target` is a `Nest`.** The beginning of `c` is the image of the beginning of `X`. -/
theorem nest : ∃ (t₁ : ℝ) (θ : ℝ → ℝ), Nest (Phi p v) Z c t₁ θ ∧ ∀ u ∈ Ico 0 t₁, ∃ u' ∈ Ico 0 t, c.run u = bv (X.run u') := by
  have hcl : MapsTo (S41.viewSphere v) (closure half) (closure half) := fun z hz => closure_chart (view_chart T.hv) hz
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2I : t₂ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self T.ht₂
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self T.ht
  obtain ⟨ψ, cψ, hψ⟩ := map_clock (F := mv) T.gc.1 mv_cont.continuousOn mv_inj.injOn
  obtain ⟨φ, cφ, hφ1, hφ2⟩ := Clock.inv cψ
  have hs : (c.map mv).Simple := fun a ha b hb h => by
    rw [hψ a ha, hψ b hb] at h
    exact cψ.mono.injOn ha hb (T.gc.1 (cψ.maps ha) (cψ.maps hb) (mv_inj h))
  obtain ⟨ψ₁, c1, h1⟩ := part_clock hs T.ht₂.1.le T.ht₂.2
  obtain ⟨φ₁, d1, i1, i1'⟩ := Clock.inv c1
  have hZcl : Z.trace ⊆ closure half := T.gZ.2.2.2
  obtain ⟨ψ₂, c2, h2⟩ := map_clock (F := p.F ∘ S41.viewSphere v) T.gZ.1
    ((T.hp.2 .left).1.1.2.comp (view_cont v T.hv).continuousOn fun z hz => hcl (hZcl hz))
    (((piece_inj T.gX T.hp).comp (view_inj T.hv).injOn hcl).mono hZcl)
  obtain ⟨φ₂, d2, i2, i2'⟩ := Clock.inv c2
  have hl : 0 < 1 - t₂ := by linarith [T.ht₂.2]
  let β : ℝ → ℝ := fun r => t₂ + (1 - t₂) * ψ₁ (φ₂ r)
  have hβ : ∀ r ∈ Icc (0 : ℝ) 1, β r ∈ Icc t₂ 1 := fun r hr => by
    have := c1.maps (d2.maps hr)
    exact ⟨by show t₂ ≤ t₂ + _; nlinarith [this.1], by show t₂ + _ ≤ 1; nlinarith [this.2]⟩
  have hβI : ∀ r ∈ Icc (0 : ℝ) 1, β r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨h2I.1.trans (hβ r hr).1, (hβ r hr).2⟩
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, Phi p v (Z.run r) = c.run (ψ (β r)) := fun r hr => by
    have e := h1 (φ₂ r) (d2.maps hr)
    rw [T.e3, h2 _ (d2.maps hr), i2 r hr, hψ _ (hβI r hr)] at e
    show bv ((p.F ∘ S41.viewSphere v) (Z.run r)) = _
    rw [e]; exact inv_mv _
  have hstart : ∀ w ∈ Icc (0 : ℝ) (ψ t₂), ∃ u ∈ Icc (0 : ℝ) t, c.run w = bv (X.run u) ∧ (w < ψ t₂ → u < t) := fun w hw => by
    have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (cψ.maps h2I).2⟩
    have h3 : φ w ≤ t₂ := by
      rw [← hφ2 t₂ h2I]; exact cφ.mono.monotoneOn hwI (cψ.maps h2I) hw.2
    have h4 := cφ.maps hwI
    have h5 : φ w / t₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h4.1 T.ht₂.1.le, (div_le_one T.ht₂.1).2 h3⟩
    refine ⟨t * (φ w / t₂), ⟨mul_nonneg htI.1 h5.1, mul_le_of_le_one_right htI.1 h5.2⟩, ?_, fun h => ?_⟩
    · rw [← N11_4Shk.run_part htI h5, T.e2, N11_4Shk.run_part h2I h5, mul_div_cancel₀ _ T.ht₂.1.ne', hψ _ h4, hφ1 w hwI]
      exact (inv_mv _).symm
    · have h6 : φ w < t₂ := by
        rw [← hφ2 t₂ h2I]; exact cφ.mono hwI (cψ.maps h2I) h
      exact mul_lt_of_lt_one_right T.ht.1 ((div_lt_one T.ht₂.1).2 h6)
  have hsets : X.run '' Icc 0 t = mv '' (c.run '' Icc 0 (ψ t₂)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h5 : u / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 T.ht.1.le, (div_le_one T.ht.1).2 hu.2⟩
      have h6 : t₂ * (u / t) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg h2I.1 h5.1, mul_le_one₀ h2I.2 h5.1 h5.2⟩
      refine ⟨_, ⟨ψ (t₂ * (u / t)), ⟨(cψ.maps h6).1, cψ.mono.monotoneOn h6 h2I (mul_le_of_le_one_right h2I.1 h5.2)⟩, rfl⟩, ?_⟩
      rw [← hψ _ h6, ← N11_4Shk.run_part h2I h5, ← T.e2, N11_4Shk.run_part htI h5, mul_div_cancel₀ _ T.ht.1.ne']
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨u, hu, e, -⟩ := hstart w hw
      exact ⟨u, hu, by rw [e]; exact (mv_inv _).symm⟩
  have hZ0 : Z.run 0 = pt 0 := T.gZ.2.1
  have hz0 : ψ (β 0) = ψ t₂ := by
    show ψ (t₂ + (1 - t₂) * ψ₁ (φ₂ 0)) = _
    rw [d2.zero, c1.zero, mul_zero, add_zero]
  have hct : c.run (ψ t₂) = Phi p v (pt 0) := by rw [← hZ0, hrun 0 hI0, hz0]
  obtain ⟨y0, hy0, ey0⟩ := T.phi_zero
  have hearly : ∀ z, p.F (S41.viewSphere v z) ∉ X.trace → Phi p v z ∉ c.run '' Ico 0 (ψ t₂) := by
    rintro z hz ⟨w, hw, e⟩
    obtain ⟨u, hu, e', -⟩ := hstart w ⟨hw.1, hw.2.le⟩
    exact hz ⟨u, ⟨hu.1, hu.2.trans htI.2⟩, (bv_inj (e.symm.trans e')).symm⟩
  refine ⟨ψ t₂, fun r => ψ (β r), ⟨T.gZ, T.gc, ?_, ?_, ?_, T.phi_chart, T.phi_inj, ?_, hz0, ?_, ?_, hrun, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (cψ.maps' T.ht₂).1
  · exact (cψ.maps' T.ht₂).2
  · obtain ⟨q, hq, -, hU, -, hb⟩ := piece_pocket_times T.gX T.hp
    have h3 := P431.pocket_comp T.gX hq
    rw [hU, hb, show (Side.left.opp) = .right from rfl, T.time_eq, N49_3Fin.trace_part X htI, hsets] at h3
    have h4 := bv_comp h3
    have e : Phi p v '' half = bv '' p.U := by
      rw [← (T.hp.2 .left).1.1.1.2.2.1.image_eq]
      conv_rhs => rw [← view_image T.hv]
      rw [image_image, image_image]; rfl
    rw [e]; exact h4
  · intro a ha b hb hab
    refine cψ.mono (hβI a ha) (hβI b hb) ?_
    have := c1.mono (d2.maps ha) (d2.maps hb) (d2.mono ha hb hab)
    show t₂ + _ < t₂ + _
    nlinarith
  · show ψ (t₂ + (1 - t₂) * ψ₁ (φ₂ 1)) = 1
    rw [d2.one, c1.one, mul_one, add_sub_cancel, cψ.one]
  · intro w hw
    have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨(cψ.maps h2I).1.trans hw.1, hw.2⟩
    have h3 : t₂ ≤ φ w := by
      rw [← hφ2 t₂ h2I]; exact cφ.mono.monotoneOn (cψ.maps h2I) hwI hw.1
    have h5 : (φ w - t₂) / (1 - t₂) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hl.le, (div_le_one hl).2 (by linarith [(cφ.maps hwI).2])⟩
    refine ⟨ψ₂ (φ₁ ((φ w - t₂) / (1 - t₂))), c2.maps (d1.maps h5), ?_⟩
    show ψ (t₂ + (1 - t₂) * ψ₁ (φ₂ (ψ₂ (φ₁ _)))) = w
    rw [i2' _ (d1.maps h5), i1 _ h5, mul_div_cancel₀ _ hl.ne', add_sub_cancel, hφ1 w hwI]
  · -- contacts
    intro s r hr
    have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    show c.run (ψ (β r)) ∈ shore s ↔ _
    rw [← hrun r hrI]
    by_cases hh : Z.run r ∈ half
    · exact ⟨fun h => absurd (T.phi_half hh) (S12G.shore_not_half h), fun h => absurd hh (S12G.shore_not_half h)⟩
    rcases N5_3Fin.closed_half_cases (hZcl ⟨r, hrI, rfl⟩) with h | ⟨w, hw, h⟩
    · rw [h, T.phi_pole]
    have h0 : w.im = 0 := le_antisymm (not_lt.1 fun h1 => hh (h ▸ ⟨w, h1, rfl⟩)) hw
    have e : Z.run r = realPt w.re := h.trans (congrArg pt (Complex.ext rfl (by simpa using h0)))
    rcases lt_trichotomy w.re 0 with hx | hx | hx
    · have h1 := T.off r hr (-w.re) (by linarith) (by rw [neg_neg]; exact e)
      obtain ⟨y, hy, ey, -⟩ := T.phi_neg h1
      rw [neg_neg] at ey
      rw [e, ey, real_shore, real_shore]
      cases s <;> simp only [Side.sign] <;> constructor <;> intro h <;> linarith
    · exfalso
      have : Z.run r = Z.run 0 := by rw [e, hx, real_zero, hZ0]
      exact hr.1.ne' (T.gZ.1 hrI hI0 this)
    · obtain ⟨y, hy, ey, -⟩ := T.phi_pos hx
      rw [e, ey, real_shore, real_shore]
      cases s <;> simp only [Side.sign] <;> constructor <;> intro h <;> linarith
  · rw [hct, ey0, real_shore]; simp only [Side.sign]; linarith
  · rw [hct, ey0, real_shore]; simp only [Side.sign]; linarith
  · intro s
    cases s
    · refine ⟨1, zero_le_one, fun x hx => ?_, fun r hr x hx e => ?_⟩
      · obtain ⟨y, hy, ey, hX⟩ := T.phi_neg hx
        have e0 : Side.left.sign * x = -x := by simp [Side.sign]
        rw [e0]
        refine ⟨ey ▸ ⟨-y, by show 0 < Side.left.sign * -y; simpa [Side.sign] using hy, rfl⟩, hearly _ hX⟩
      · exact T.off r hr x hx (by simpa [Side.sign] using e)
    · refine ⟨0, le_rfl, fun x hx => ?_, fun r hr x hx e => hx⟩
      obtain ⟨y, hy, ey, hX⟩ := T.phi_pos hx
      have e0 : Side.right.sign * x = x := by simp [Side.sign]
      rw [e0]
      exact ⟨ey ▸ ⟨y, by show 0 < Side.right.sign * y; simpa [Side.sign] using hy, rfl⟩, hearly _ hX⟩
  · intro u hu
    obtain ⟨u', hu', e, h⟩ := hstart u ⟨hu.1, hu.2.le⟩
    exact ⟨u', ⟨hu'.1, h hu.2⟩, e⟩

end Tgt
end CriticalFK.P432
