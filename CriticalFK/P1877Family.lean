import CriticalFK.P1877Place
import CriticalFK.P1877Around
import CriticalFK.P376Geometry

/-! P1877: the finite family of recipes. A key is a compartment, a height, a bin and two arrival points of the net; to each key belongs
a kit. `effect` is the crossing for one field, `select_event` the event of the fields which selects a member of the family. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- A recipe with the constant b on the region and no tube. -/
theorem plain {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4}) (b : ℝ) :
    ∃ r : S18.Recipe, RecipeOK r ∧ S16.ConstantNear K r.shift b := by
  obtain ⟨f, h1, h2, h3, -, W, h5, h6, h7⟩ := P376.exists_plateau_neighborhood hK
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const) :
      IsOpen {w : ℂ | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4}) h
  have hs : (S18.Recipe.mk (fun w => b * f w) (fun _ => 0) 0).shift = fun w => b * f w := by
    funext w; simp [S18.Recipe.shift]
  have ht : tsupport (S18.Recipe.mk (fun w => b * f w) (fun _ => 0) 0).shift ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4} := by
    rw [hs]; exact (tsupport_mul_subset_right (f := fun _ => b) (g := f)).trans h3
  refine ⟨⟨fun w => b * f w, fun _ => 0, 0⟩, ⟨contDiff_const.mul h1, contDiff_const, h2.mul_left (f := fun _ => b),
    HasCompactSupport.zero, disjoint_left.2 fun w hw hw' => ?_, fun w hw => ?_⟩, W, h5, h6, fun w hw => ?_⟩
  · have h1 := (ht hw).1
    have h2 : ‖w‖ ≤ shellGeometry.inner - shellGeometry.clearance := by simpa using hw'
    norm_num [shellGeometry] at h2
    linarith
  · rw [mem_ball_zero_iff]; linarith [(ht hw).2]
  · rw [hs]; simp [h7 w hw]

/-- The constants of the family. -/
structure Frame where
  ξ : Ioi (0:ℝ)
  D : ST2.DGMetric
  r : H20.CapShape
  M : ℕ
  z : Fin M → ℂ
  s : ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  a : ℝ
  e : ℝ
  d : ℝ
  m : ℕ
  n : ℕ
  Z : Fin (n+1) → ℂ
  H : Finset ℚ

namespace Frame
variable (f : Frame)

def lam : ℝ := S18.weight f.ξ.val f.m

/-- Keys: compartment, height, bin, arrivals. -/
abbrev Key := Fin f.M × {b : ℚ // b ∈ insert 0 f.H} × Fin f.r.bins × (Fin 2 → Fin (f.n+1))

def rm (j : Fin f.M) (k : Fin f.r.bins) : Room := room f.r k (f.z j) f.s

structure Good : Prop where
  crit : ST2.IsCriticalDG f.ξ f.D
  geo : f.r.Geometry
  packed : Packed f.z f.s
  moduli : Moduli f.lo f.hi
  e_pos : 0 < f.e
  e_le : f.e ≤ f.a / 16
  d_pos : 0 < f.d
  d_le : f.d ≤ 1/40
  small : (f.r.corridor + 8 * f.e) * f.lam + 2 * (f.e * f.lam) ≤ f.lo 0 / 2
  step : ∃ n, rad n ≤ f.lo 0 / 8 ∧ 10 * f.d ≤ f.hi n
  circle : ∀ i, ‖f.Z i‖ = 2
  net : ∀ (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (V : Set Chart) (p : Chart) (z : Fin (f.n+1) → Chart), 0 < w →
    P02.IsLocalLengthMetric m → Fits f.lo f.hi s w m → coord s ⁻¹' Metric.ball 0 4 ⊆ V → 2 < ‖coord s p‖ → entry s m V p ≠ ∞ →
    (∀ i, coord s (z i) = f.Z i) → ∀ i, (∀ k, P02.internalDistance m V p (z i) ≤ P02.internalDistance m V p (z k)) →
      Hit s m V p (f.Z i) f.d (f.e * f.lam * w)

/-- A kit for each key. -/
theorem kits (hf : f.Good) (hA : Access) (hS : Scenes) (hC : Cheap) (hP : Passage) : ∃ kt : f.Key → Kit,
    (∀ κ I, RecipeOK ((kt κ).R I) ∧ S16.ConstantNear (closure (f.rm κ.1 κ.2.2.1).V) ((kt κ).R I).shift (κ.2.1.1:ℝ)) ∧
    ∀ κ, (f.rm κ.1 κ.2.2.1).Good → 8 * f.d ≤ dist (f.Z (κ.2.2.2 0)) (f.Z (κ.2.2.2 1)) →
      (kt κ).Good (f.rm κ.1 κ.2.2.1) (fun j => f.Z (κ.2.2.2 j)) f.ξ.val f.lo f.hi f.d f.e f.r.corridor f.a f.lam (κ.2.1.1:ℝ) := by
  have key : ∀ κ : f.Key, ∃ kt : Kit,
      (∀ I, RecipeOK (kt.R I) ∧ S16.ConstantNear (closure (f.rm κ.1 κ.2.2.1).V) (kt.R I).shift (κ.2.1.1:ℝ)) ∧
      ((f.rm κ.1 κ.2.2.1).Good → 8 * f.d ≤ dist (f.Z (κ.2.2.2 0)) (f.Z (κ.2.2.2 1)) →
        kt.Good (f.rm κ.1 κ.2.2.1) (fun j => f.Z (κ.2.2.2 j)) f.ξ.val f.lo f.hi f.d f.e f.r.corridor f.a f.lam (κ.2.1.1:ℝ)) := by
    intro κ
    by_cases h : (f.rm κ.1 κ.2.2.1).Good ∧ 8 * f.d ≤ dist (f.Z (κ.2.2.2 0)) (f.Z (κ.2.2.2 1))
    · obtain ⟨kt, hk⟩ := kit hA hS hC hP f.ξ.2 hf.moduli h.1 (x := fun j => f.Z (κ.2.2.2 j)) (lo' := f.a) (fun j => hf.circle _) hf.d_pos hf.d_le h.2
        (κ.2.1.1:ℝ) hf.e_pos hf.geo.2.1 (weight_pos _ _) (by linarith [hf.e_le]) hf.small hf.step
      exact ⟨kt, hk.ok, fun _ _ => hk⟩
    · obtain ⟨-, h2, h3⟩ := region_ok hf.geo κ.2.2.1 hf.packed.2.1 (hf.packed.2.2.1 κ.1)
      obtain ⟨R, hR⟩ := plain h2 h3 (κ.2.1.1:ℝ)
      exact ⟨⟨0, Fin.elim0, Fin.elim0, fun _ => ∅, 0, fun _ => R⟩, fun _ => hR, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose kt h1 h2 using key
  exact ⟨kt, h1, h2⟩

variable {f}

/-- The selection of the member (κ,I): both arrivals are the nearest points of the net, and I is the set of open gates. -/
def Selects (kt : f.Key → Kit) (c : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (V : Set Chart) (p : Fin 2 → Chart)
    (κ : f.Key) (I : Finset (Fin (kt κ).N)) : Prop :=
  (∀ j k, P02.internalDistance m V (p j) (point c (f.Z (κ.2.2.2 j))) ≤ P02.internalDistance m V (p j) (point c (f.Z k))) ∧
    (kt κ).OpenAt (f.rm κ.1 κ.2.2.1).Bd c w m I

/-- A member is selected for each compartment, height and bin. -/
theorem exists_member (kt : f.Key → Kit) (c : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (V : Set Chart) (p : Fin 2 → Chart)
    (j : Fin f.M) (b : {b : ℚ // b ∈ insert 0 f.H}) (k : Fin f.r.bins) :
    ∃ (i : Fin 2 → Fin (f.n+1)) (I : Finset (Fin (kt (j, b, k, i)).N)), Selects kt c w m V p (j, b, k, i) I := by
  choose i hi using fun j => Finite.exists_min fun k => P02.internalDistance m V (p j) (point c (f.Z k))
  exact ⟨i, Finset.univ.filter fun g => ∀ v ∈ (kt (j, b, k, i)).Y ((kt (j, b, k, i)).side g),
    P02.internalDistance m (coord c ⁻¹' (f.rm j k).Bd) (point c ((kt (j, b, k, i)).g g)) (point c v) ≤
      ENNReal.ofReal ((kt (j, b, k, i)).θ * w), hi, fun g => by simp⟩

/-- The crossing for one field and the selected member. -/
theorem effect (hf : f.Good) {kt : f.Key → Kit}
    (hk : ∀ κ, (f.rm κ.1 κ.2.2.1).Good → 8 * f.d ≤ dist (f.Z (κ.2.2.2 0)) (f.Z (κ.2.2.2 1)) →
      (kt κ).Good (f.rm κ.1 κ.2.2.1) (fun j => f.Z (κ.2.2.2 j)) f.ξ.val f.lo f.hi f.d f.e f.r.corridor f.a f.lam (κ.2.1.1:ℝ))
    {c : S15.GridCode} (hc : Safe c) {V : Set Chart} {p₀ p₁ : Chart} (hV : IsOpen V) (hdV : disk c ⊆ V) (h0 : p₀ ∉ disk c)
    (h1 : p₁ ∉ disk c) {F : PlaneField} (hm : P02.IsLocalLengthMetric (P569.fieldMetric f.ξ f.D F))
    (hfit : Fits f.lo f.hi (actualShell c) (S18.weight f.ξ.val (actualShell c).label) (P569.fieldMetric f.ξ f.D F))
    (hvis : Visits (P569.fieldMetric f.ξ f.D F) c V p₀ p₁) {κ : f.Key} {I : Finset (Fin (kt κ).N)}
    (hsel : Selects kt (actualShell c) (S18.weight f.ξ.val (actualShell c).label) (P569.fieldMetric f.ξ f.D F) V ![p₀, p₁] κ I)
    (hW : P569.Weighted f.ξ.val (((kt κ).R I).placed (actualShell c)) (P569.fieldMetric f.ξ f.D F)
      (P569.fieldMetric f.ξ f.D (F + regular ⊤ (((kt κ).R I).placed (actualShell c))))) {A : ℝ} {p q : Chart}
    (hF : H20.MetricFit f.r f.a A f.e (sub (actualShell c) (f.z κ.1) f.s f.m) κ.2.2.1
      (P569.fieldMetric f.ξ f.D (shift F (κ.2.1.1:ℝ))) (S18.weight f.ξ.val ((actualShell c).label + f.m)) p q) :
    Crosses (P569.fieldMetric f.ξ f.D (F + regular ⊤ (((kt κ).R I).placed (actualShell c)))) (disk c) V p₀ p₁ p q
      (P02.internalDistance (P569.fieldMetric f.ξ f.D (shift F (κ.2.1.1:ℝ)))
        (placed (sub (actualShell c) (f.z κ.1) f.s f.m) (band f.r.scale)) p q)
      (f.r.corridor + 8 * f.e) f.a f.e (S18.weight f.ξ.val ((actualShell c).label + f.m)) := by
  have hr := P1450.radius_pos c
  have hs := full_of_safe hc
  have hw := weight_pos f.ξ.val (actualShell c).label
  have hlam : 0 < f.lam := weight_pos _ _
  have hl := (hf.moduli 0).1
  have he := hf.e_pos
  rw [weight_add] at hF ⊢
  obtain ⟨hroom, hFit⟩ := fit_of hf.crit hf.geo hr hf.packed.2.1 (hf.packed.2.2.1 κ.1) hF
  have hZ : ∀ i, coord (actualShell c) (point (actualShell c) (f.Z i)) = f.Z i := fun i =>
    coord_point hs (by rw [hf.circle]; norm_num)
  have hanc := anchors_of hf.moduli hf.net hV hdV h0 h1 hw hm hfit hvis hZ hsel.1
  obtain ⟨n, hn1, hn2⟩ := hf.step
  have hsmall := hf.small
  have hcor := hf.geo.2.1
  have h8 := separated hm hfit hanc.disk hw (d := f.d) (τ := f.e * f.lam) (n := n) hf.moduli (by positivity)
    (by nlinarith [mul_pos he hlam, mul_pos hcor hlam]) hn2 hanc.hits hanc.finite hanc.old
  have h := (hk κ hroom h8).effect (actualShell c) _ _ _ V ![p₀, p₁] ![p, q] I hs hw hm hfit hanc hFit hsel.2 hW
  rw [placed_sub hr, shift_metric hf.crit, disk_eq]
  exact h

end Frame
end CriticalFK.P1877
