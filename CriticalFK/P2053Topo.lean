import CriticalFK.ST3Sphere
import CriticalFK.P30Sph
import CriticalFK.P546Loops
import IGBlueprint.Lib.N11_4TglSph

/-! P2053, plane topology: a homeomorphism f of a neighbourhood of a closed set X, which moves every point by at most δ, carries two points
separated by X to two points separated by f '' X, up to δ (`carry`). Far from X this is the logarithm criterion of Eilenberg (`joined_back`),
near X the components are carried by f. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N11_4Tgk
namespace CriticalFK.P2053

/-- Two points in one connected set off X. -/
def Joined (X : Set ST1.Sphere) (x y : ST1.Sphere) : Prop := ∃ C, IsPreconnected C ∧ x ∈ C ∧ y ∈ C ∧ Disjoint C X

variable {X : Set ST1.Sphere} {x y z : ST1.Sphere}

theorem Joined.symm (h : Joined X x y) : Joined X y x := let ⟨C, a, b, c, d⟩ := h; ⟨C, a, c, b, d⟩

theorem Joined.trans (h : Joined X x y) (h' : Joined X y z) : Joined X x z := by
  obtain ⟨C, a, b, c, d⟩ := h
  obtain ⟨C', a', b', c', d'⟩ := h'
  exact ⟨C ∪ C', a.union y c b' a', .inl b, .inr c', disjoint_union_left.2 ⟨d, d'⟩⟩

theorem Joined.component (h : Joined X x y) : y ∈ connectedComponentIn Xᶜ x := by
  obtain ⟨C, a, b, c, d⟩ := h
  exact a.subset_connectedComponentIn b (disjoint_left.1 d) c

theorem joined_of (h : y ∈ connectedComponentIn Xᶜ x) : Joined X x y := by
  have hx : x ∈ Xᶜ := by
    by_contra h'; rw [connectedComponentIn_eq_empty h'] at h; exact h
  exact ⟨_, isPreconnected_connectedComponentIn, mem_connectedComponentIn hx, h, disjoint_left.2 (connectedComponentIn_subset _ _)⟩

/-- Joined points are joined by a path. -/
theorem Joined.path (hX : IsClosed X) (h : Joined X x y) : ∃ c : C(unitInterval, ST1.Sphere), c 0 = x ∧ c 1 = y ∧ ∀ s, c s ∉ X := by
  have hx : x ∈ Xᶜ := by obtain ⟨C, a, b, c, d⟩ := h; exact disjoint_left.1 d b
  have h1 : IsOpen (connectedComponentIn Xᶜ x) := hX.isOpen_compl.connectedComponentIn
  have h2 := h1.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hx)
  obtain ⟨p, hp⟩ := h2.joinedIn x (mem_connectedComponentIn hx) y (h.component)
  exact ⟨p.toContinuousMap, p.source, p.target, fun s => connectedComponentIn_subset _ _ (hp s)⟩

theorem joined_path (c : C(unitInterval, ST1.Sphere)) (h : ∀ s, c s ∉ X) : Joined X (c 0) (c 1) :=
  ⟨range c, isPreconnected_range c.continuous, ⟨_, rfl⟩, ⟨_, rfl⟩, disjoint_left.2 (by rintro _ ⟨s, rfl⟩; exact h s)⟩

/-! ### Cross ratios -/

theorem sarg_low (x y : ST1.Sphere) : dist x y ≤ 4 * sarg x y := by
  have h : dist x y ≤ Real.pi * sarg x y := sdist_le_pi_mul x y
  nlinarith [Real.pi_le_four, sarg_nonneg x y]

theorem sarg_high (x y : ST1.Sphere) : 2 * sarg x y ≤ dist x y := two_sarg_le_sdist x y

theorem sarg_tri (x y z : ST1.Sphere) : sarg x z ≤ sarg x y + sarg y z := by
  have h := norm_sub_le_norm_sub_add_norm_sub (vec x) (vec y) (vec z)
  rw [norm_vec_sub, norm_vec_sub, norm_vec_sub] at h
  linarith

theorem sarg_symm (x y : ST1.Sphere) : sarg x y = sarg y x := by
  have h := norm_sub_rev (vec x) (vec y)
  rw [norm_vec_sub, norm_vec_sub] at h
  linarith

def g (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

theorem g_pos (z : ℂ) : 0 < g z := Real.sqrt_pos.2 (by positivity)

theorem norm_sarg (z w : ℂ) : ‖z - w‖ = sarg (pt z) (pt w) * (g z * g w) := by
  have e : sarg (pt z) (pt w) = ‖z - w‖ / (g z * g w) := rfl
  rw [e, div_mul_cancel₀ _ (mul_pos (g_pos z) (g_pos w)).ne']

/-- The cross ratio is near 1 if z and w are near each other. -/
theorem cross {δ : ℝ} (hδ : 0 < δ) {z w a b : ℂ} (h1 : dist (pt z : ST1.Sphere) (pt w) ≤ δ) (h2 : 8 * δ ≤ dist (pt z : ST1.Sphere) (pt b))
    (h3 : 7 * δ ≤ dist (pt w : ST1.Sphere) (pt a)) : ‖(z - a) * (w - b) / ((z - b) * (w - a)) - 1‖ < 1 := by
  have e1 := sarg_high (pt z) (pt w)
  have e2 := sarg_low (pt z) (pt b)
  have e3 := sarg_low (pt w) (pt a)
  have e4 : sarg (pt a) (pt b) ≤ sarg (pt w) (pt a) + sarg (pt z) (pt w) + sarg (pt z) (pt b) := by
    have k1 := sarg_tri (pt a) (pt w) (pt b)
    have k2 := sarg_tri (pt w) (pt z) (pt b)
    rw [sarg_symm (pt a) (pt w)] at k1
    rw [sarg_symm (pt w) (pt z)] at k2
    linarith
  have e5 := sarg_nonneg (pt z) (pt w)
  have n1 : z - b ≠ 0 := by
    rw [← norm_pos_iff, norm_sarg]; exact mul_pos (by linarith) (mul_pos (g_pos _) (g_pos _))
  have n2 : w - a ≠ 0 := by
    rw [← norm_pos_iff, norm_sarg]; exact mul_pos (by linarith) (mul_pos (g_pos _) (g_pos _))
  have e : (z - a) * (w - b) / ((z - b) * (w - a)) - 1 = (z - w) * (a - b) / ((z - b) * (w - a)) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, norm_mul, div_lt_one (by positivity), norm_sarg, norm_sarg, norm_sarg, norm_sarg]
  set s := sarg (pt z) (pt w)
  set m := sarg (pt z) (pt b)
  set n := sarg (pt w) (pt a)
  set t := sarg (pt a) (pt b)
  have hs : s ≤ δ / 2 := by linarith
  have hm : 2 * δ ≤ m := by linarith
  have hn : 7 / 4 * δ ≤ n := by linarith
  have key : s * t < m * n := by
    have k1 : s * t ≤ s * (n + s + m) := mul_le_mul_of_nonneg_left e4 e5
    have k2 : s * (n + s + m) ≤ δ / 2 * (n + δ / 2 + m) := by
      apply mul_le_mul hs (by linarith) (by linarith) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hn), mul_pos hδ hδ]
  have hp : 0 < g z * g w * (g a * g b) := mul_pos (mul_pos (g_pos _) (g_pos _)) (mul_pos (g_pos _) (g_pos _))
  calc s * (g z * g w) * (t * (g a * g b)) = s * t * (g z * g w * (g a * g b)) := by ring
    _ < m * n * (g z * g w * (g a * g b)) := mul_lt_mul_of_pos_right key hp
    _ = _ := by ring

theorem slit {u : ℂ} (h : ‖u - 1‖ < 1) : u ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inl ?_)
  have h1 := (Complex.abs_re_le_norm (u - 1)).trans_lt h
  rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
  linarith

theorem pt_ne {δ : ℝ} (hδ : 0 < δ) {x : ST1.Sphere} {a : ℂ} (h : 7 * δ ≤ dist x (pt a)) : x ≠ pt a := by
  rintro rfl; rw [dist_self] at h; linarith

/-- **Eilenberg's criterion for a small motion**: what a small motion of X does not separate, X does not separate. -/
theorem joined_back {δ : ℝ} (hδ : 0 < δ) (hX : IsClosed X) {f : ST1.Sphere → ST1.Sphere} (hf : ContinuousOn f X)
    (hd : ∀ x ∈ X, dist (f x) x ≤ δ) (h1 : X ⊆ range pt) (h2 : f '' X ⊆ range pt) {a b : ℂ}
    (ha : ∀ x ∈ X, 8 * δ ≤ dist x (pt a)) (hb : ∀ x ∈ X, 8 * δ ≤ dist x (pt b)) (h : Joined (f '' X) (pt a) (pt b)) : Joined X (pt a) (pt b) := by
  have hc : IsClosed (f '' X) := (hX.isCompact.image_of_continuousOn hf).isClosed
  have ha' : ∀ x ∈ X, 7 * δ ≤ dist (f x) (pt a) := fun x hx => by
    linarith [ha x hx, hd x hx, dist_triangle x (f x) (pt a), dist_comm x (f x)]
  have hb' : ∀ x ∈ X, 7 * δ ≤ dist (f x) (pt b) := fun x hx => by
    linarith [hb x hx, hd x hx, dist_triangle x (f x) (pt b), dist_comm x (f x)]
  have ha₀ : ∀ x ∈ X, 7 * δ ≤ dist x (pt a) := fun x hx => by linarith [ha x hx]
  have hb₀ : ∀ x ∈ X, 7 * δ ≤ dist x (pt b) := fun x hx => by linarith [hb x hx]
  have hm : (pt a : ST1.Sphere) ∈ (f '' X)ᶜ := by rintro ⟨x, hx, e⟩; exact pt_ne hδ (ha' x hx) e
  obtain ⟨l, hl, hl'⟩ := sep_log hc hc.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    (disjoint_left.2 (connectedComponentIn_subset _ _)) (mem_connectedComponentIn hm) (h.component)
  have hn : ∀ x ∈ X, ‖rat a b x / rat a b (f x) - 1‖ < 1 := by
    intro x hx
    obtain ⟨w, hw⟩ := h2 ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := h1 hx
    have k1 : v ≠ b := fun e => pt_ne hδ (hb₀ _ hx) (e ▸ rfl)
    have k2 : w ≠ b := fun e => pt_ne hδ (hb' _ hx) (by rw [← hw, e])
    have k3 : w ≠ a := fun e => pt_ne hδ (ha' _ hx) (by rw [← hw, e])
    rw [← hw, rat_pt a k1, rat_pt a k2, div_div_div_eq]
    refine cross hδ ?_ (hb _ hx) (by rw [hw]; exact ha' _ hx)
    rw [hw, dist_comm]; exact hd _ hx
  refine IGBlueprint.Lib.N11_4Tgl.log_sep hX (fun h => pt_ne hδ (ha₀ _ h) rfl) (fun h => pt_ne hδ (hb₀ _ h) rfl)
    (l := fun x => l (f x) + Complex.log (rat a b x / rat a b (f x))) ?_ fun x hx => ?_
  · refine (hl.comp hf (mapsTo_image _ _)).add (ContinuousOn.clog (ContinuousOn.div ?_ ?_ ?_) fun x hx => slit (hn x hx))
    · exact fun x hx => (rat_cont a (pt_ne hδ (hb₀ x hx))).continuousWithinAt
    · exact fun x hx => (rat_cont a (pt_ne hδ (hb' x hx))).comp_continuousWithinAt (hf x hx)
    · exact fun x hx => rat_ne (pt_ne hδ (ha' x hx)) (pt_ne hδ (hb' x hx))
  · have k1 := rat_ne (pt_ne hδ (ha' x hx)) (pt_ne hδ (hb' x hx))
    have k2 := rat_ne (pt_ne hδ (ha₀ x hx)) (pt_ne hδ (hb₀ x hx))
    rw [Complex.exp_add, hl' _ ⟨x, hx, rfl⟩, Complex.exp_log (div_ne_zero k2 k1), mul_div_cancel₀ _ k1]

/-- Two near points far from X are not separated. -/
theorem joined_near {δ : ℝ} (hδ : 0 < δ) (hX : IsClosed X) (hne : X.Nonempty) (h1 : X ⊆ range pt) {a b : ℂ} (hab : dist (pt a : ST1.Sphere) (pt b) ≤ δ)
    (ha : ∀ x ∈ X, 8 * δ ≤ dist x (pt a)) : Joined X (pt a) (pt b) := by
  have hb : ∀ x ∈ X, 7 * δ ≤ dist x (pt b) := fun x hx => by
    linarith [ha x hx, dist_triangle x (pt b) (pt a), dist_comm (pt a : ST1.Sphere) (pt b)]
  have ha₀ : ∀ x ∈ X, 7 * δ ≤ dist x (pt a) := fun x hx => by linarith [ha x hx]
  obtain ⟨x₀, hx₀⟩ := hne
  have r0 := rat_ne (pt_ne hδ (ha₀ x₀ hx₀)) (pt_ne hδ (hb x₀ hx₀))
  have hn : ∀ x ∈ X, ‖rat a b x / rat a b x₀ - 1‖ < 1 := by
    intro x hx
    obtain ⟨v, rfl⟩ := h1 hx
    obtain ⟨w, rfl⟩ := h1 hx₀
    have k1 : v ≠ b := fun e => pt_ne hδ (hb _ hx) (e ▸ rfl)
    have k2 : w ≠ b := fun e => pt_ne hδ (hb _ hx₀) (e ▸ rfl)
    have k3 := cross hδ (z := a) (w := b) (a := v) (b := w) hab (by rw [dist_comm]; exact ha _ hx₀) (by rw [dist_comm]; exact hb _ hx)
    rw [rat_pt a k1, rat_pt a k2, div_div_div_eq]
    convert k3 using 3
    rw [← neg_sub a v, ← neg_sub b w, ← neg_sub a w, ← neg_sub b v, neg_mul_neg, neg_mul_neg, mul_comm (b - v)]
  refine IGBlueprint.Lib.N11_4Tgl.log_sep hX (fun h => pt_ne hδ (ha₀ _ h) rfl) (fun h => pt_ne hδ (hb _ h) rfl)
    (l := fun x => Complex.log (rat a b x₀) + Complex.log (rat a b x / rat a b x₀)) ?_ fun x hx => ?_
  · refine continuousOn_const.add (ContinuousOn.clog (ContinuousOn.div ?_ continuousOn_const fun _ _ => r0) fun x hx => slit (hn x hx))
    exact fun x hx => (rat_cont a (pt_ne hδ (hb x hx))).continuousWithinAt
  · rw [Complex.exp_add, Complex.exp_log r0, Complex.exp_log (div_ne_zero (rat_ne (pt_ne hδ (ha₀ x hx)) (pt_ne hδ (hb x hx))) r0),
      mul_div_cancel₀ _ r0]

end CriticalFK.P2053
