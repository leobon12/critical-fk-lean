import CriticalFK.P2009Coord
import CriticalFK.P2009Join
import CriticalFK.P2063Rim
import CriticalFK.P1486Base

/-! P2009: points of the disk in use which are far from each other in the chart of the partner are far from each other in the first chart
(`far_apart`, for one sample). -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace CriticalFK.P2009
open ST1 I01 S03 P490 P579 P1491

theorem slot_mod {n : ℕ+} {M : Decorated n} (E : EmbeddedDisk M) (i : ℕ) : E.slotTrace (i % E.filling.1) = E.slotTrace i := by
  unfold EmbeddedDisk.slotTrace
  rw [P160.boundary_mod]

/-- The inverse of an injective continuous map on a compact set. -/
theorem inv_cont' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X] {S : Set X} {a : X → Y} (hS : IsCompact S)
    (ha : ContinuousOn a S) (hi : InjOn a S) : ContinuousOn (Function.invFunOn a S) (a '' S) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨a '' (S ∩ t), ((hS.inter_right ht).image_of_continuousOn (ha.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem h2, h1⟩, Function.invFunOn_eq h2⟩, h2⟩
  · rintro ⟨⟨p, ⟨h1, h2⟩, rfl⟩, h3⟩
    refine ⟨?_, h3⟩
    have := hi (Function.invFunOn_mem h3) h1 (Function.invFunOn_eq h3)
    change _ ∈ t
    rwa [this]

section One
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y y' : TargetedSample} {J : JoinedDisk y.main.1 y.main.2} {J' : JoinedDisk y'.main.1 y'.main.2}
  {tw : Bool} {Φ : FlagSphere (representative J'.sample.1).1.val → FlagSphere (representative J.sample.1).1.val} {z z' : PalmSample}
  {h : FlagSphere (representative J.sample.1).1.val → Sphere} {h' : FlagSphere (representative J'.sample.1).1.val → Sphere}

theorem exact_pos {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : Coloured.ExactAt red J) : 0 < p := by
  obtain ⟨i, -, -⟩ := h.2.2.2.2
  have := i.isLt
  omega

/-- The two charts of the disk in use. -/
theorem two_charts (C : Core red e r P y y' J J' tw Φ) (hJ : Coloured.ExactAt red J) (hJ' : Coloured.ExactAt red J')
    (H : ChartFor red z y J h) (H' : ChartFor red z' y' J' h') :
    TwoCharts (representative J'.sample.1) (zMap z).1.val (zMap z').1.val (Coloured.interiorAt red J').cell (fun x => h (Φ x)) h' (zPlace z) (zPlace z')
      (Coloured.interiorAt red J').flags := by
  have hm : MapsTo Φ (Coloured.interiorAt red J').cell (Coloured.interiorAt red J).cell := fun x hx =>
    C.sub (C.cell ▸ mem_image_of_mem Φ hx)
  refine ⟨place_conformal z, place_conformal z', fun x hx x' hx' he => C.inj hx hx' (H.inj (hm hx) (hm hx') he), H'.inj, H.cont.comp C.cont hm, H'.cont,
    fun t ht => ?_, ⟨tw, fun t ht => ?_⟩, fun x hx => ?_⟩
  · exact fun x hx => .inl (.inl (mem_iUnion₂.2 ⟨t, ht, hx⟩))
  · obtain ⟨t', h1, -, h2⟩ := C.flag t ht
    have h3 : t' ∈ (Coloured.interiorAt red J).flags := by
      by_contra hc
      have hr : P1742.RingFlag J t' := by
        by_contra hr; exact hc (P1486.flag_mem hJ hr)
      have hmem : pt (representative J.sample.1) t' (triangleCorner (cr (!red))) ∈ (Coloured.interiorAt red J).cell :=
        C.sub (.inl (.inl (mem_iUnion₂.2 ⟨t', h1, _, rfl⟩)))
      exact P1742.cell_ne_cap hJ hmem (by rw [bary_corner, ite_eq_left rfl]; exact one_ne_zero) hr
    obtain ⟨u, hu⟩ := chart_flag H hJ h3
    obtain ⟨u', hu'⟩ := chart_flag H' hJ' ht
    exact ⟨u, u', fun p => ⟨by rw [h2, hu], hu' p⟩⟩
  · rcases hx with (hx | hx) | ⟨h0, -⟩
    · obtain ⟨t, ht, p, hp⟩ := mem_iUnion₂.1 hx
      exact .inl ⟨t, ht, p, hp.symm⟩
    · right
      obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      obtain ⟨a', h1⟩ := C.side a
      obtain ⟨c, h2⟩ := C.dart a'
      obtain ⟨d, h3⟩ := H.sides c
      have h4 : h (Φ x) ∈ zPlace z '' tutteSideTrace (zMap z) d := by
        rw [← h3, ← h2, ← h1]; exact mem_image_of_mem h (mem_image_of_mem Φ ha)
      exact image_mono (side_rim (M := zMap z) d) h4
    · exact absurd h0 (exact_pos hJ').ne'

/-- **A long part of the rim outside a small round disk.** -/
theorem rim_outside (C : Core red e r P y y' J J' tw Φ) {A : Set Sphere} {ε : ℝ} (hq : 16 ≤ (usedDisk red e r y J).filling.1)
    (hap : ∀ i < (usedDisk red e r y J).filling.1, ∀ j < (usedDisk red e r y J).filling.1,
      1/8 * ((usedDisk red e r y J).filling.1 : ℝ) ≤ |(i:ℝ) - j| → |(i:ℝ) - j| ≤ (1 - 1/8) * (usedDisk red e r y J).filling.1 →
      ∀ p ∈ (usedDisk red e r y J).slotTrace i, ∀ q ∈ (usedDisk red e r y J).slotTrace j, ε ≤ dist (h p) (h q))
    (hA : ∀ a ∈ A, ∀ b ∈ A, dist a b < ε) :
    ∃ m : ℕ, ∀ k ≤ (Coloured.interiorAt red J').filling.1 / 8, ∀ p ∈ (Coloured.interiorAt red J').slotTrace (m + k), h (Φ p) ∉ A := by
  obtain ⟨s, hs⟩ := C.slot
  have hsz := C.size
  rw [hsz]
  set q := (usedDisk red e r y J).filling.1 with hqdef
  have hq0 : 0 < q := by omega
  have slot : ∀ i, ∀ p ∈ (Coloured.interiorAt red J').slotTrace i, Φ p ∈ (usedDisk red e r y J).slotTrace ((i + s) % q) := by
    intro i p hp
    rw [← slot_mod, hsz] at hp
    have := hs (i % q) (Nat.mod_lt _ hq0)
    rw [Nat.mod_add_mod] at this
    rw [← this]; exact mem_image_of_mem Φ hp
  by_cases hex : ∃ i < q, ∃ p ∈ (usedDisk red e r y J).slotTrace i, h p ∈ A
  · obtain ⟨i, hi, p, hp, hpA⟩ := hex
    refine ⟨i + q/4 + 1 + (q - s % q), fun k hk p' hp' hA' => ?_⟩
    have h1 := slot _ p' hp'
    have hsq := Nat.mod_lt s hq0
    have e1 : (i + q/4 + 1 + (q - s % q) + k + s) % q = (i + (q/4 + 1 + k)) % q := by
      have h2 := Nat.div_add_mod s q
      have : i + q/4 + 1 + (q - s % q) + k + s = i + (q/4 + 1 + k) + q * (s / q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [e1] at h1
    set o := q/4 + 1 + k with ho
    have o1 : q < 4 * o := by omega
    have o2 : 8 * o ≤ 3 * q + 8 := by omega
    have r1 : (q:ℝ) < 4 * o := by exact_mod_cast o1
    have r2 : 8 * (o:ℝ) ≤ 3 * q + 8 := by exact_mod_cast o2
    have r3 : (16:ℝ) ≤ q := by exact_mod_cast hq
    have key : 1/8 * (q:ℝ) ≤ |(i:ℝ) - ((i + o) % q : ℕ)| ∧ |(i:ℝ) - ((i + o) % q : ℕ)| ≤ (1 - 1/8) * q := by
      rcases Nat.lt_or_ge (i + o) q with h2 | h2
      · rw [Nat.mod_eq_of_lt h2]
        push_cast
        rw [show (i:ℝ) - (i + o) = -o by ring, abs_neg, abs_of_nonneg (by positivity)]
        constructor <;> linarith
      · have e2 : (i + o) % q = i + o - q := by
          rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
        rw [e2, Nat.cast_sub h2]
        push_cast
        rw [show (i:ℝ) - (i + o - q) = q - o by ring, abs_of_nonneg (by linarith)]
        constructor <;> linarith
    exact absurd (hA _ hpA _ hA') (not_lt.2 (hap i hi _ (Nat.mod_lt _ hq0) key.1 key.2 p hp _ h1))
  · push Not at hex
    exact ⟨0, fun k _ p hp => hex _ (Nat.mod_lt _ hq0) _ (slot _ p hp)⟩

/-- **The main step**, for one sample. -/
theorem far_apart (C : Core red e r P y y' J J' tw Φ) (hJ : Coloured.ExactAt red J) (hJ' : Coloured.ExactAt red J')
    (H : ChartFor red z y J h) (H' : ChartFor red z' y' J' h') {c κ : ℝ} (hκ : 0 < κ) (hW : Wide (Coloured.interiorAt red J') h' c κ)
    (hL : LongRim (Coloured.interiorAt red J') h' c) (hq : 16 ≤ (usedDisk red e r y J).filling.1) {ρ ε ε₂ : ℝ} (hρ : 0 < ρ)
    (hlev : ∀ (b : Bool) (ζ : ℂ), ∃ s ∈ Ioo (ρ ^ 2) ρ, ∀ S ⊆ (Coloured.interiorAt red J').cell, IsCompact S → IsPreconnected S →
      (∀ x ∈ S, h (Φ x) ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (h (Φ x)) - ζ‖ = s) → ∀ x ∈ S, ∀ x' ∈ S, dist (h' x) (h' x') ≤ κ / 4)
    (hap : ∀ i < (usedDisk red e r y J).filling.1, ∀ j < (usedDisk red e r y J).filling.1,
      1/8 * ((usedDisk red e r y J).filling.1 : ℝ) ≤ |(i:ℝ) - j| → |(i:ℝ) - j| ≤ (1 - 1/8) * (usedDisk red e r y J).filling.1 →
      ∀ p ∈ (usedDisk red e r y J).slotTrace i, ∀ q ∈ (usedDisk red e r y J).slotTrace j, ε ≤ dist (h p) (h q))
    (hfar : ∀ (b : Bool) (ζ : ℂ), ‖ζ‖ ≤ 1 → ∀ x ∈ sphereChartDomain b, ∀ x' ∈ sphereChartDomain b,
      ‖sphereCoordinate b x - ζ‖ ≤ ρ → ‖sphereCoordinate b x' - ζ‖ ≤ ρ → dist x x' < ε)
    (hnear : ∀ b, ∀ x ∈ sphereChartDomain b, ‖sphereCoordinate b x‖ ≤ 1 → ∀ x', dist x x' < ε₂ →
      x' ∈ sphereChartDomain b ∧ ‖sphereCoordinate b x' - sphereCoordinate b x‖ < ρ ^ 2)
    {x x' : FlagSphere (representative J'.sample.1).1.val} (hx : x ∈ (Coloured.interiorAt red J').cell) (hx' : x' ∈ (Coloured.interiorAt red J').cell)
    {S₀ : Set (FlagSphere (representative J.sample.1).1.val)} (h1 : S₀ ⊆ (usedDisk red e r y J).cell) (h2 : IsPreconnected S₀) (h3 : Φ x ∈ S₀) (h4 : Φ x' ∈ S₀)
    (h5 : ∀ a ∈ S₀, ∀ b ∈ S₀, dist (h a) (h b) < ε₂) : dist (h' x) (h' x') < c := by
  by_contra hcon
  rw [not_lt] at hcon
  have gI' := P1742.geo hJ'
  have T := two_charts C hJ hJ' H H'
  have hcK : IsCompact (Coloured.interiorAt red J').cell := (P1486.cell_closed red J').isCompact
  -- the connected set round `x`
  obtain ⟨b, hb, hb1⟩ := coord_pick (h (Φ x))
  set ζ := sphereCoordinate b (h (Φ x)) with hζ
  obtain ⟨s, hs, hlev⟩ := hlev b ζ
  have hs0 : 0 < s := (pow_pos hρ 2).trans hs.1
  have : Nonempty (FlagSphere (representative J'.sample.1).1.val) := ⟨x⟩
  have hinv : ∀ w ∈ S₀, Function.invFunOn Φ (Coloured.interiorAt red J').cell w ∈ (Coloured.interiorAt red J').cell ∧
      Φ (Function.invFunOn Φ (Coloured.interiorAt red J').cell w) = w := fun w hw => by
    have h6 : w ∈ Φ '' (Coloured.interiorAt red J').cell := by rw [C.cell]; exact h1 hw
    exact ⟨Function.invFunOn_mem h6, Function.invFunOn_eq h6⟩
  set A₀ := Function.invFunOn Φ (Coloured.interiorAt red J').cell '' S₀ with hA₀
  have a1 : IsPreconnected A₀ := h2.image _ (((inv_cont' hcK C.cont C.inj).mono (by rw [C.cell]; exact h1)))
  have a2 : A₀ ⊆ (Coloured.interiorAt red J').cell := by rintro _ ⟨w, hw, rfl⟩; exact (hinv w hw).1
  have a3 : ∀ p ∈ (Coloured.interiorAt red J').cell, Φ p ∈ S₀ → p ∈ A₀ := fun p hp hp' =>
    ⟨Φ p, hp', C.inj (hinv _ hp').1 hp (hinv _ hp').2⟩
  have a4 : ∀ p ∈ A₀, h (Φ p) ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (h (Φ p)) - ζ‖ < s := by
    rintro _ ⟨w, hw, rfl⟩
    rw [(hinv w hw).2]
    obtain ⟨g1, g2⟩ := hnear b _ hb hb1 (h w) (h5 _ h3 _ hw)
    exact ⟨g1, g2.trans hs.1⟩
  -- the part of the rim
  obtain ⟨m, hm⟩ := rim_outside C (h := h) (A := {v | v ∈ sphereChartDomain b ∧ ‖sphereCoordinate b v - ζ‖ ≤ s}) hq hap
    fun v hv v' hv' => hfar b ζ hb1 v hv.1 v' hv'.1 (hv.2.trans hs.2.le) (hv'.2.trans hs.2.le)
  set B₀ := P2063.run (Coloured.interiorAt red J') m ((Coloured.interiorAt red J').filling.1 / 8) with hB₀
  have b1 : IsPreconnected B₀ := P2063.run_connected gI' _ _
  have b2 : B₀ ⊆ (Coloured.interiorAt red J').cell := (P2063.run_rim _ _ _).trans (P2063.rim_cell _)
  have b3 : ∀ p ∈ B₀, ¬ (h (Φ p) ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (h (Φ p)) - ζ‖ ≤ s) := by
    intro p hp
    obtain ⟨k, hk, hp⟩ := mem_iUnion₂.1 hp
    exact hm k hk p hp
  obtain ⟨i, j, hi, hj, u, hu, v, hv, huv⟩ := hL m
  rw [slot_mod] at hu hv
  have hu : u ∈ B₀ := mem_iUnion₂.2 ⟨i, hi, hu⟩
  have hv : v ∈ B₀ := mem_iUnion₂.2 ⟨j, hj, hv⟩
  -- the circle
  set S := {p | p ∈ (Coloured.interiorAt red J').cell ∧ h (Φ p) ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (h (Φ p)) - ζ‖ = s} with hS
  have s1 : IsClosed S := T.cont.preimage_isClosed_of_isClosed hcK.isClosed (circle_closed b ζ s)
  have s2 : IsCompact S := hcK.of_isClosed_subset s1 fun p hp => hp.1
  have aS : ∀ p ∈ A₀, p ∉ S := fun p hp hpS => (a4 p hp).2.ne hpS.2.2
  have bS : ∀ p ∈ B₀, p ∉ S := fun p hp hpS => b3 p hp ⟨hpS.2.1, hpS.2.2.le⟩
  obtain ⟨Q, q1, q2, q3, q4⟩ := joined_off hJ' (S := S) s1 (a := x) (b := u) (Q := fun T => Small κ (h' '' T))
    (fun A B hAB hB x hx y hy => hB x (image_mono hAB hx) y (image_mono hAB hy)) (fun x hx => absurd hx (by simp))
    (fun T hT hTc hTs => by
      obtain ⟨R, r1, r2, ⟨p, p1, p2⟩, ⟨p', p3, p4⟩⟩ := hW T A₀ B₀ (hT.trans fun p hp => hp.1) a2 b2 ⟨⟨x, a3 x hx h3⟩, a1⟩ ⟨⟨u, hu⟩, b1⟩ hTs
        ⟨x, a3 x hx h3, x', a3 x' hx' h4, hcon⟩ ⟨u, hu, v, hv, huv⟩
      refine ⟨A₀ ∪ R ∪ B₀, ?_, (a1.union p p2 p1 r2).union p' (.inr p3) p4 b1, .inl (.inl (a3 x hx h3)), .inr hu⟩
      rintro w ((hw | hw) | hw)
      · exact ⟨a2 hw, fun h => aS w hw (hT h)⟩
      · exact r1 hw
      · exact ⟨b2 hw, fun h => bS w hw (hT h)⟩)
    (fun p => by
      obtain ⟨W, w1, w2, w3⟩ := small_part s2 (H'.cont.mono fun p hp => hp.1) (δ := κ/4) (by positivity)
        (fun T hT hTc hTp => hlev T (fun p hp => (hT hp).1) hTc hTp fun p hp => (hT hp).2) p
      refine ⟨W, w1, w2, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨p', hp', rfl⟩, rfl⟩
      have := w3 p hp p' hp'
      linarith) s2
  obtain ⟨w, hw, hw'⟩ := crosses q2 (T.cont.mono fun p hp => (q1 hp).1) q3 q4 (a4 x (a3 x hx h3)) (b3 u hu)
  exact (q1 hw).2 ⟨(q1 hw).1, hw'⟩
end One

end CriticalFK.P2009
#print axioms CriticalFK.P2009.far_apart
