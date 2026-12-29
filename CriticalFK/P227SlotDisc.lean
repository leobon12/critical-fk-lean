import CriticalFK.P227SFan
import CriticalFK.P227Compare

/-! P227: the paths of one slot in the closed disk. A target is good if it is a test, or if the fan with this target put
in front has all facts of a fan. All facts of `SFan.Ok` are proved here in the disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {e : CallerEndpoints} {h : Fld dWin}

/-- The contacts of each path accumulate at the source. -/
def Accum (e : CallerEndpoints) (h : Fld dWin) : Prop :=
  ∀ j, ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε, t < 1 ∧ (fan0 e h j).run t ∉ disc

structure AllFan (e : CallerEndpoints) (h : Fld dWin) : Prop where
  fan : FanProp e h
  geo : GeometricFan dWin (pt e.1) (fan0 e h)
  acc : Accum e h

structure SlotDisc (e : CallerEndpoints) (h : Fld dWin) : Prop where
  all : AllFan e h
  dense : DenseList e
  near : NearMiss e h

def GoodT (e : CallerEndpoints) (h : Fld dWin) : Set ℂ := {y | (∃ j, y = e.2 j) ∨ AllFan (consList y e) h}

theorem view (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) : ∃ (v : ℕ → ℂ) (p : ℕ → Curve), DiskFan e.1 v p ∧
    GeometricFan dWin (pt e.1) p ∧ (∀ j, ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε, t < 1 ∧ (p j).run t ∉ disc) ∧ (∀ k, p k = pathTo e h (v k)) ∧
    (∃ i, v i = y) ∧ ∀ j, ∃ k, v k = e.2 j := by
  rcases hy with ⟨j, rfl⟩ | hy
  · exact ⟨e.2, fan0 e h, H.all.fan.disk, H.all.geo, H.all.acc, fun _ => rfl, ⟨j, rfl⟩, fun j => ⟨j, rfl⟩⟩
  · exact ⟨(consList y e).2, fan0 (consList y e) h, hy.fan.disk, hy.geo, hy.acc, fun _ => rfl, ⟨0, rfl⟩, fun j => ⟨j + 1, rfl⟩⟩

theorem test_good (e : CallerEndpoints) (h : Fld dWin) (j : ℕ) : e.2 j ∈ GoodT e h := Or.inl ⟨j, rfl⟩

theorem inDisc_time {c : Curve} (hg : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Ioo s t, c.run u ∈ onSphere dWin) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s < t) (h2 : t ≤ 1) :
    ∃ u ∈ Ioo s t, c.run u ∈ disc := by rw [← dWin_sphere]; exact hg s t h0 h1 h2

/-- A path follows a test path up to any time before its end. -/
theorem follow (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (b : ℂ) :
    ∃ j, e.2 j ≠ b ∧ ∃ q ∈ unitInterval, (pathTo e h y).part 0 r = (fan0 e h j).part 0 q ∧ (pathTo e h y).run r = (fan0 e h j).run q := by
  obtain ⟨v, p, hd, hg, -, hp, ⟨i, rfl⟩, hv⟩ := view H hy
  obtain ⟨τ, hτ, hτd⟩ := inDisc_time (hg.2.2.2.2.2.2.2 i) h0 h1 le_rfl
  obtain ⟨O, hO, hO'⟩ := near_visits hd i hτd
  obtain ⟨⟨k, k1, k2⟩, ⟨k', k3, k4⟩⟩ := dense_sides H.dense (hd.target i) (hd.ne i) hO
  obtain ⟨j, hj, hjO⟩ : ∃ j, e.2 j ≠ b ∧ e.2 j ∈ O := by
    by_cases h2 : e.2 k = b
    · exact ⟨k', fun h3 => (k2.trans k4).ne (by rw [h2, h3]), k3⟩
    · exact ⟨k, h2, k1⟩
  obtain ⟨m, hm⟩ := hv j
  have hpj : p m = fan0 e h j := by rw [hp m, hm]; rfl
  have τI : τ ∈ unitInterval := ⟨h0.trans hτ.1.le, hτ.2.le⟩
  have hin := (hO' m (hm ▸ hjO)).2 ⟨τ, τI, rfl⟩
  obtain ⟨w, hw, hwe⟩ := hin
  have h2 : (p i).run r ∈ (p i).run '' Icc 0 τ := ⟨r, ⟨h0, hτ.1.le⟩, rfl⟩
  rw [way_eq hd τI hw hwe.symm] at h2
  obtain ⟨q, hq, hqe⟩ := h2
  have qI : q ∈ unitInterval := ⟨hq.1, hq.2.trans hw.2⟩
  refine ⟨j, hj, q, qI, ?_, ?_⟩
  · rw [← hp i, ← hpj]
    exact P222.common_prefix_eq (hd.facts.simple i) (hd.facts.simple m) (hd.facts.meets i m) ⟨h0, h1.le⟩ qI hqe.symm
  · rw [← hp i, ← hpj]; exact hqe.symm

theorem path_facts (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) : (pathTo e h y).Simple ∧ (pathTo e h y).start = pt e.1 ∧
    (pathTo e h y).finish = pt y ∧ (pathTo e h y).trace ⊆ closure disc ∧ ‖y‖ = 1 ∧ e.1 ≠ y ∧
    (∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Ioo s t, (pathTo e h y).run u ∈ disc) ∧
    ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε, t < 1 ∧ (pathTo e h y).run t ∉ disc := by
  obtain ⟨v, p, hd, hg, ha, hp, ⟨i, rfl⟩, -⟩ := view H hy
  rw [← hp i]
  exact ⟨hd.facts.simple i, hd.start i, hd.finish i, hd.inside i, hd.target i, hd.ne i, fun s t => inDisc_time (hg.2.2.2.2.2.2.2 i), ha i⟩

theorem disc_off (H : SlotDisc e h) {y y' : ℂ} (hy : y ∈ GoodT e h) (hy' : y' ∈ GoodT e h) (hne : y ≠ y') : pt y ∉ (pathTo e h y').trace := by
  rintro ⟨q, hq, hqe⟩
  have h1 : q < 1 := lt_of_le_of_ne hq.2 fun e1 => hne (by
    have := (path_facts H hy').2.2.1
    rw [e1] at hqe
    exact OnePoint.coe_injective (hqe.symm.trans this))
  obtain ⟨j, hj, w, hw, -, hwe⟩ := follow H hy' hq.1 h1 y
  obtain ⟨v, p, hd, -, -, hp, ⟨i, rfl⟩, hv⟩ := view H hy
  obtain ⟨m, hm⟩ := hv j
  refine hd.facts.off i m (fun h2 => hj (by rw [← hm, h2])) ?_
  rw [hd.finish i, hp m, hm]
  exact ⟨w, hw, hwe.symm.trans hqe⟩

theorem disc_meet (H : SlotDisc e h) {y y' : ℂ} (hy : y ∈ GoodT e h) (hy' : y' ∈ GoodT e h) : Meets (pathTo e h y) (pathTo e h y') := by
  intro r hr q hq he
  by_cases hyy : y = y'
  · subst hyy
    rw [(path_facts H hy).1 hr hq he]
  have r1 : r < 1 := lt_of_le_of_ne hr.2 fun e1 => disc_off H hy hy' hyy
    ⟨q, hq, by rw [← he, e1]; exact (path_facts H hy).2.2.1⟩
  have q1 : q < 1 := lt_of_le_of_ne hq.2 fun e1 => disc_off H hy' hy (Ne.symm hyy)
    ⟨r, hr, by rw [he, e1]; exact (path_facts H hy').2.2.1⟩
  obtain ⟨j, -, b, hb, h1, h2⟩ := follow H hy hr.1 r1 0
  obtain ⟨v, p, hd, -, -, hp, ⟨i, rfl⟩, hv⟩ := view H hy'
  obtain ⟨m, hm⟩ := hv j
  have hpj : p m = fan0 e h j := by rw [hp m, hm]; rfl
  rw [h1, ← hp i, ← hpj]
  refine (P222.common_prefix_eq (hd.facts.simple i) (hd.facts.simple m) (hd.facts.meets i m) hq hb ?_).symm
  rw [hp i, ← he, h2, hpj]

/-! ### Common beginnings -/

def Joined (c d : Curve) : Prop := ∃ a : Curve, a.Nontrivial ∧ a.Prefix c ∧ a.Prefix d

theorem Joined.symm {c d : Curve} (h : Joined c d) : Joined d c := by obtain ⟨a, h1, h2, h3⟩ := h; exact ⟨a, h1, h3, h2⟩

theorem prefix_sub {c : Curve} {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hst : s ≤ t) (ht0 : 0 < t) : (c.part 0 s).Prefix (c.part 0 t) := by
  refine ⟨s / t, ⟨div_nonneg hs.1 ht.1, (div_le_one ht0).2 hst⟩, ?_⟩
  rw [cut_part c ht ⟨le_rfl, zero_le_one⟩ ⟨div_nonneg hs.1 ht.1, (div_le_one ht0).2 hst⟩, mul_zero, mul_div_cancel₀ _ ht0.ne']

theorem prefix_pos {c a : Curve} {t : ℝ} (ht : t ∈ unitInterval) (h : c.part 0 t = a) (ha : a.Nontrivial) : 0 < t := by
  refine lt_of_le_of_ne ht.1 fun h0 => ?_
  rw [← h0, part_const] at h
  have h2 : a.trace.Nontrivial := ha
  rw [← h, DefectA06.trace_const] at h2
  exact h2.not_subsingleton subsingleton_singleton

theorem prefix_trans {a b c : Curve} (h1 : a.Prefix b) (h2 : b.Prefix c) : a.Prefix c := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  refine ⟨t * s, ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, ?_⟩
  rw [cut_part c ht ⟨le_rfl, zero_le_one⟩ hs, mul_zero]

theorem Joined.trans {c d g : Curve} (h : Joined c d) (h' : Joined d g) : Joined c g := by
  obtain ⟨a, h1, h2, ⟨s, hs, hsa⟩⟩ := h
  obtain ⟨b, k1, ⟨t, ht, htb⟩, k3⟩ := h'
  have s0 := prefix_pos hs hsa h1
  have t0 := prefix_pos ht htb k1
  rcases le_total s t with hst | hst
  · have := prefix_sub (c := d) hs ht hst t0
    rw [hsa, htb] at this
    exact ⟨a, h1, h2, prefix_trans this k3⟩
  · have := prefix_sub (c := d) ht hs hst s0
    rw [hsa, htb] at this
    exact ⟨b, k1, prefix_trans this h2, k3⟩

theorem disc_connected : IsPreconnected (disc : Set Sph) := SphereRiemann.isRegion_disc.2.2

theorem disc_pre (H : SlotDisc e h) {y y' : ℂ} (hy : y ∈ GoodT e h) (hy' : y' ∈ GoodT e h) : Joined (pathTo e h y) (pathTo e h y') := by
  have half : (1 / 2 : ℝ) ∈ unitInterval := by constructor <;> norm_num
  have key : ∀ {y : ℂ}, y ∈ GoodT e h → ∃ j, Joined (pathTo e h y) (fan0 e h j) := fun hy => by
    obtain ⟨j, -, q, hq, h1, -⟩ := follow H hy half.1 (by norm_num : (1 / 2 : ℝ) < 1) 0
    exact ⟨j, _, nontrivial_part (path_facts H hy).1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) half.2, ⟨1 / 2, half, rfl⟩, ⟨q, hq, h1.symm⟩⟩
  obtain ⟨j, hj⟩ := key hy
  obtain ⟨k, hk⟩ := key hy'
  refine hj.trans (Joined.trans ?_ hk.symm)
  have hd := H.all.fan.disk
  by_cases hjk : j = k
  · subst hjk
    exact ⟨(fan0 e h j).part 0 1, nontrivial_part (hd.facts.simple j) le_rfl zero_lt_one le_rfl, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  obtain ⟨a, ⟨s, hs, hsa⟩, h2, V, W, hV, hW, hVW, -, -⟩ := hd.facts.separated j k hjk
  refine ⟨a, ?_, ⟨s, hs, hsa⟩, h2⟩
  rw [← hsa]
  refine nontrivial_part (hd.facts.simple j) le_rfl (lt_of_le_of_ne hs.1 fun h0 => ?_) hs.2
  have ha : onSphere dWin \ a.trace = disc := by
    rw [← hsa, ← h0, part_const, DefectA06.trace_const, dWin_sphere]
    refine Set.sdiff_singleton_eq_self ?_
    have := hd.start j
    change (fan0 e h j).run 0 = _ at this
    rw [this]; exact not_disc_of_circle hd.source
  rw [ha] at hV hW
  obtain ⟨z, hz, rfl⟩ := hV
  obtain ⟨w, hw, rfl⟩ := hW
  exact hVW ((disc_connected.connectedComponentIn hz).trans (disc_connected.connectedComponentIn hw).symm)

/-! ### Excursions -/

theorem exc_test {g : Curve} (hg : g ∈ S10.fanExcursions dWin (fan0 e h)) : ∃ j, S10.InteriorExcursion dWin (fan0 e h j) g := hg

theorem disc_onE (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) {u : Sph} (hu : u ∈ (pathTo e h y).trace) (hud : u ∈ disc) :
    ∃ g ∈ S10.fanExcursions dWin (fan0 e h), u ∈ g.openTrace := by
  obtain ⟨r, hr, rfl⟩ := hu
  have r1 : r < 1 := lt_of_le_of_ne hr.2 fun e1 => not_disc_of_circle (path_facts H hy).2.2.2.2.1 (by
    rw [← (path_facts H hy).2.2.1]; show (pathTo e h y).run 1 ∈ disc; rw [← e1]; exact hud)
  obtain ⟨j, -, q, hq, -, h2⟩ := follow H hy hr.1 r1 0
  have hg := H.all.geo
  have hO : IsOpen (onSphere dWin) := by rw [dWin_sphere]; exact disc_open
  obtain ⟨a, ha, h3⟩ := P222.exists_excursion hO (hg.2.2.2.2.1 j).1 (by rw [(hg.2.2.2.2.1 j).2.1]; exact hg.1) (hg.2.2.2.2.1 j).2.2.1
    (hg.2.2.2.2.1 j).2.2.2 hq (by rw [dWin_sphere, ← h2]; exact hud)
  exact ⟨a, ⟨j, ha⟩, h2 ▸ h3⟩

theorem disc_runs (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) {g : Curve} (hg : g ∈ S10.fanExcursions dWin (fan0 e h))
    (hne : ((pathTo e h y).trace ∩ g.openTrace).Nonempty) : ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ (pathTo e h y).part s t = g := by
  obtain ⟨v, p, -, hG, -, hp, ⟨i, rfl⟩, hv⟩ := view H hy
  obtain ⟨j, hj⟩ := hg
  obtain ⟨m, hm⟩ := hv j
  have hpj : p m = fan0 e h j := by rw [hp m, hm]; rfl
  rw [← hp i] at hne ⊢
  exact hG.2.2.2.2.2.2.1 i g ⟨m, hpj ▸ hj⟩ hne

theorem disc_cross (H : SlotDisc e h) {g : Curve} (hg : g ∈ S10.fanExcursions dWin (fan0 e h)) :
    g.Simple ∧ g.start ∉ disc ∧ g.finish ∉ disc ∧ g.openTrace ⊆ disc ∧ g.trace ⊆ closure disc := by
  have h1 := H.all.geo.2.2.1.1 g hg
  rw [dWin_sphere] at h1
  exact ⟨h1.1, fun hh => (disc_open.frontier_eq ▸ h1.2.2.1).2 hh, fun hh => (disc_open.frontier_eq ▸ h1.2.2.2).2 hh, h1.2.1, exc_closure H.all.geo hg⟩

theorem disc_offE (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) {g : Curve} (hg : g ∈ S10.fanExcursions dWin (fan0 e h)) : pt y ∉ g.trace := by
  intro hyg
  obtain ⟨j, s, t, hs, hst, ht, eg, -, -, ho⟩ := id hg
  have hd := H.all.fan.disk
  have hsub : g.trace ⊆ (fan0 e h j).trace := by
    rw [eg, N15_1.trace_part _ hs hst.le ht]; exact image_mono (Icc_subset_Icc hs ht)
  obtain ⟨r, hr⟩ : ∃ r, r ∈ Ioo s t := ⟨(s + t) / 2, by linarith, by linarith⟩
  have hrg : (fan0 e h j).run r ∈ g.openTrace := by
    rw [eg, P222.openTrace_part (hd.facts.simple j) hs hst ht]; exact ⟨r, hr, rfl⟩
  obtain ⟨k, hk, q, hq, -, h2⟩ := follow H (test_good e h j) (hs.trans hr.1.le) (hr.2.trans_le ht) y
  obtain ⟨s', t', h0', hst', ht', eg'⟩ := disc_runs H (test_good e h k) hg ⟨_, ⟨q, hq, rfl⟩, by
    change (fan0 e h j).run r = _ at h2
    show (fan0 e h k).run q ∈ _; rw [← h2]; exact hrg⟩
  refine disc_off H hy (test_good e h k) hk.symm ?_
  rw [← eg', N15_1.trace_part _ h0' hst'.le ht'] at hyg
  exact image_mono (Icc_subset_Icc h0' ht') hyg

/-! ### The gap of an interior point -/

theorem disc_gap (H : SlotDisc e h) {y : ℂ} (hy : y ∈ GoodT e h) {τ : ℝ} (hτ : τ ∈ unitInterval) (hu : (pathTo e h y).run τ ∈ disc) :
    ∃ l r : ℝ, Gap e.1 (pathTo e h y) τ l r ∧
      ∀ y' ∈ GoodT e h, (pathTo e h y).run τ ∈ (pathTo e h y').trace ↔ l < S04.turn e.1 y' ∧ S04.turn e.1 y' < r := by
  have τ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e1 => not_disc_of_circle (path_facts H hy).2.2.2.2.1 (by
    rw [← (path_facts H hy).2.2.1]; show (pathTo e h y).run 1 ∈ disc; rw [← e1]; exact hu)
  obtain ⟨j, -, b, hb, h1, h2⟩ := follow H hy hτ.1 τ1 0
  obtain ⟨l, r, G, hte, hx⟩ := visit_gap H.all.fan H.dense H.near hb (h2 ▸ hu)
  have b0 : 0 < b := lt_of_le_of_ne hb.1 fun e0 => by
    have h3 : (fan0 e h j).run b ∉ disc := by
      rw [← e0]
      have h4 := H.all.fan.disk.start j
      change (fan0 e h j).run 0 = _ at h4
      rw [h4]; exact not_disc_of_circle H.all.fan.disk.source
    exact h3 (h2 ▸ hu)
  have τ0 : 0 < τ := lt_of_le_of_ne hτ.1 fun e0 => by
    have h3 := (path_facts H hy).2.1
    change (pathTo e h y).run 0 = _ at h3
    rw [← e0, h3] at hu; exact not_disc_of_circle H.all.fan.disk.source hu
  have time : ∀ x ∈ unitInterval, (pathTo e h y).run (τ * x) = (fan0 e h j).run (b * x) := fun x hx => P222.prefix_run hτ hb h1 hx
  have tim : ∀ ρ ∈ Icc 0 τ, ∃ x ∈ unitInterval, ρ = τ * x := fun ρ hρ =>
    ⟨ρ / τ, ⟨div_nonneg hρ.1 τ0.le, (div_le_one τ0).2 hρ.2⟩, (mul_div_cancel₀ _ τ0.ne').symm⟩
  have tim' : ∀ ρ ∈ Icc 0 b, ∃ x ∈ unitInterval, ρ = b * x := fun ρ hρ =>
    ⟨ρ / b, ⟨div_nonneg hρ.1 b0.le, (div_le_one b0).2 hρ.2⟩, (mul_div_cancel₀ _ b0.ne').symm⟩
  have mem : ∀ {c x : ℝ}, 0 < c → x ∈ unitInterval → c * x ∈ Icc 0 c := fun hc hx => ⟨mul_nonneg hc.le hx.1, by nlinarith [hx.2]⟩
  have back : ∀ {q : Sph}, (∃ ρ ∈ Icc 0 b, (fan0 e h j).run ρ = q) → ∃ ρ ∈ Icc 0 τ, (pathTo e h y).run ρ = q := by
    rintro q ⟨ρ, hρ, rfl⟩
    obtain ⟨x, hx, rfl⟩ := tim' ρ hρ
    exact ⟨τ * x, mem τ0 hx, time x hx⟩
  refine ⟨l, r, ⟨G.nonneg, G.lt, G.lt_one, ?_, back G.left, back G.right, ?_⟩, fun y' hy' => ?_⟩
  · intro ρ hρ w hw hwe
    obtain ⟨x, hx, rfl⟩ := tim ρ hρ
    exact G.free (b * x) (mem b0 hx) w hw ((time x hx).symm.trans hwe)
  · obtain ⟨ρ, hρ, hc, hl⟩ := G.last
    obtain ⟨x, hx, rfl⟩ := tim' ρ ⟨hρ.1, hρ.2.le⟩
    have x1 : x < 1 := by by_contra hh; have := hρ.2; nlinarith
    refine ⟨τ * x, ⟨mul_nonneg τ0.le hx.1, by nlinarith⟩, ?_, ?_⟩
    · rw [time x hx]; exact hc
    · intro ρ' hρ'
      obtain ⟨x', hx', rfl⟩ := tim ρ' ⟨(mul_nonneg τ0.le hx.1).trans hρ'.1.le, hρ'.2⟩
      rw [time x' hx']
      exact hl _ ⟨by have := hρ'.1; nlinarith [lt_of_mul_lt_mul_left hρ'.1 τ0.le], (mem b0 hx').2⟩
  · rw [h2]
    rcases hy' with ⟨k, rfl⟩ | hy'
    · exact hte k
    · exact hx y' hy'.fan

end CriticalFK.P227
#print axioms CriticalFK.P227.disc_pre
#print axioms CriticalFK.P227.disc_gap
