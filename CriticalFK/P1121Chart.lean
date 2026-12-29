import CriticalFK.P1076Disk
import CriticalFK.P201TrLaw
import CriticalFK.P38Mobius
import CriticalFK.P38ConformalEquiv
import CriticalFK.P201Null

/-! The chart of an exterior side: ONE fractional linear map of the whole sphere, which sends
the coordinate pole to a finite point `q` and a point `p` of the other side to the pole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical
namespace CriticalFK.P1121
open S10

variable (p q : ℂ)

/-- `z ↦ 1 / (z - p) + q` on the sphere. -/
def M : Sph ≃ₜ Sph :=
  (Lib.SphereTopology.toPole p).trans (P38.affineSphere 1 q one_ne_zero)

theorem M_p : M p q (pt p) = pole := by
  show P38.affineSphere 1 q one_ne_zero (Lib.SphereTopology.toPole p (pt p)) = _
  rw [Lib.SphereTopology.toPole_self]; rfl

theorem M_pt {z : ℂ} (h : z ≠ p) : M p q (pt z) = pt ((z - p)⁻¹ + q) := by
  show P38.affineSphere 1 q one_ne_zero (Lib.SphereTopology.toPole p (pt z)) = _
  rw [Lib.SphereTopology.toPole_apply_pt,
    show IGBlueprint.invert (pt (z - p)) = pt (z - p)⁻¹ from ite_eq_right (sub_ne_zero.2 h)]
  exact (P38.affineSphere_some _ _ _ _).trans (by rw [one_mul]; rfl)

theorem M_pole : M p q pole = pt q := by
  show P38.affineSphere 1 q one_ne_zero (Lib.SphereTopology.toPole p pole) = _
  have h : Lib.SphereTopology.toPole p pole = pt 0 := rfl
  rw [h]
  exact (P38.affineSphere_some _ _ _ _).trans (by rw [mul_zero, zero_add]; rfl)

theorem Ms_q : (M p q).symm (pt q) = pole := by rw [← M_pole p q, Homeomorph.symm_apply_apply]

theorem Ms_pt {w : ℂ} (h : w ≠ q) : (M p q).symm (pt w) = pt ((w - q)⁻¹ + p) := by
  have h1 : (w - q)⁻¹ + p ≠ p := by simpa using sub_ne_zero.2 h
  rw [Homeomorph.symm_apply_eq, M_pt p q h1]
  simp

def g : ℂ → ℂ := localCoord (M p q)
def f : ℂ → ℂ := localCoord (M p q).symm

theorem g_eq {z : ℂ} (h : z ≠ p) : g p q z = (z - p)⁻¹ + q := by
  show value (M p q (pt z)) = _; rw [M_pt p q h]; rfl

theorem f_eq {w : ℂ} (h : w ≠ q) : f p q w = (w - q)⁻¹ + p := by
  show value ((M p q).symm (pt w)) = _; rw [Ms_pt p q h]; rfl

theorem pt_g {z : ℂ} (h : z ≠ p) : pt (g p q z) = M p q (pt z) := by rw [g_eq p q h, M_pt p q h]
theorem pt_f {w : ℂ} (h : w ≠ q) : pt (f p q w) = (M p q).symm (pt w) := by
  rw [f_eq p q h, Ms_pt p q h]

theorem g_ne {z : ℂ} (h : z ≠ p) : g p q z ≠ q := by
  rw [g_eq p q h]; simpa using sub_ne_zero.2 h
theorem f_ne {w : ℂ} (h : w ≠ q) : f p q w ≠ p := by
  rw [f_eq p q h]; simpa using sub_ne_zero.2 h

theorem f_g {z : ℂ} (h : z ≠ p) : f p q (g p q z) = z := by
  rw [f_eq p q (g_ne p q h), g_eq p q h]; simp
theorem g_f {w : ℂ} (h : w ≠ q) : g p q (f p q w) = w := by
  rw [g_eq p q (f_ne p q h), f_eq p q h]; simp

/-- The plane without a point. -/
def co (a : ℂ) : Window := ⟨{a}ᶜ, isOpen_compl_singleton⟩

theorem diff_g : DifferentiableOn ℂ (g p q) {p}ᶜ := by
  have h : DifferentiableOn ℂ (fun z : ℂ => (z - p)⁻¹ + q) {p}ᶜ := fun z hz =>
    (((differentiableAt_id.sub_const p).inv (sub_ne_zero.2 hz)).add_const q).differentiableWithinAt
  exact h.congr fun z hz => g_eq p q hz

theorem diff_f : DifferentiableOn ℂ (f p q) {q}ᶜ := by
  have h : DifferentiableOn ℂ (fun z : ℂ => (z - q)⁻¹ + p) {q}ᶜ := fun z hz =>
    (((differentiableAt_id.sub_const q).inv (sub_ne_zero.2 hz)).add_const p).differentiableWithinAt
  exact h.congr fun z hz => f_eq p q hz

theorem g_conf : IsConformalBijection (g p q) (co p) (co q) :=
  ⟨diff_g p q, fun _ hz => g_ne p q hz, fun z hz w hw e => by
    rw [← f_g p q hz, ← f_g p q hw, e], fun w hw => ⟨f p q w, f_ne p q hw, g_f p q hw⟩⟩

theorem pn_co (W : Window) : P201.pn W q ≤ co q := fun _ h => h.2

/-- The part of the plane which the chart sends into `W`. -/
def pull (W : Window) : Window := P38.conformalPullWindow (g_conf p q) (P201.pn W q)

theorem pull_bij (W : Window) : IsConformalBijection (g p q) (pull p q W) (P201.pn W q) :=
  P38.conformalPullWindow_bijection (g_conf p q) (pn_co q W)

theorem ne_of_pull {W : Window} {z : ℂ} (h : z ∈ points (pull p q W)) : z ≠ p := h.1

theorem mem_pull {W : Window} {z : ℂ} : z ∈ points (pull p q W) ↔ M p q (pt z) ∈ onSphere W := by
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨_, h2, pt_g p q h1⟩
  · intro h
    have hz : z ≠ p := by rintro rfl; rw [M_p] at h; exact P201.pole_onSphere W h
    rw [← pt_g p q hz] at h
    exact ⟨hz, P201.mem_onSphere.1 h, g_ne p q hz⟩

theorem pull_f {W : Window} {w : ℂ} (h : w ∈ P201.pn W q) : f p q w ∈ points (pull p q W) :=
  ⟨f_ne p q h.2, by show g p q (f p q w) ∈ P201.pn W q; rw [g_f p q h.2]; exact h⟩

theorem f_bij (W : Window) : IsConformalBijection (f p q) (P201.pn W q) (pull p q W) :=
  ⟨(diff_f p q).mono fun _ h => h.2, fun _ h => pull_f p q h, fun z hz w hw e => by
    rw [← g_f p q hz.2, ← g_f p q hw.2, e], fun z hz => ⟨g p q z, hz.2, f_g p q hz.1⟩⟩

theorem tendsto_f : Tendsto (f p q) (𝓝[≠] q) (cobounded ℂ) := by
  apply P201.tendsto_of_pt
  have h : Tendsto (fun w : ℂ => (M p q).symm (pt w)) (𝓝 q) (𝓝 pole) := by
    have := ((M p q).symm.continuous.comp OnePoint.continuous_coe).tendsto q
    rwa [show ((M p q).symm ∘ (fun w : ℂ => (w : Sph))) q = pole from Ms_q p q] at this
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using (pt_f p q hw).symm

theorem ev_ne : ∀ᶠ z in cobounded ℂ, z ≠ p := by
  have : IsBounded ({p} : Set ℂ) := isBounded_singleton
  exact isBounded_def.1 this

theorem tendsto_g : Tendsto (g p q) (cobounded ℂ) (𝓝 q) := by
  rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff]
  have h : Tendsto (fun z : ℂ => M p q (pt z)) (cobounded ℂ) (𝓝 (pt q)) := by
    have := ((M p q).continuous.tendsto pole).comp P201.tendsto_pt_cobounded
    rwa [M_pole] at this
  refine h.congr' ?_
  filter_upwards [ev_ne p] with z hz using (pt_g p q hz).symm

theorem pull_compl_bdd {W : Window} (hq : q ∈ W) : IsBounded (pull p q W : Set ℂ)ᶜ := by
  rw [isBounded_def, compl_compl]
  filter_upwards [ev_ne p, (tendsto_g p q).eventually (W.isOpen.mem_nhds hq)] with z h1 h2
  exact ⟨h1, h2, g_ne p q h1⟩

theorem sphere_pull {W : Window} (hq : q ∈ W) : onSphere (pull p q W) ∪ {pole} = M p q ⁻¹' onSphere W := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    refine iff_of_true (Or.inr rfl) ?_
    show M p q pole ∈ onSphere W
    rw [M_pole]; exact ⟨q, hq, rfl⟩
  | coe z =>
    constructor
    · rintro (h | h)
      · exact (mem_pull p q).1 (P201.mem_onSphere.1 h)
      · exact absurd h (OnePoint.coe_ne_infty z)
    · exact fun h => Or.inl (P201.mem_onSphere.2 ((mem_pull p q).2 h))

/-- The chart of `P201` for every bounded disk around `q`. -/
theorem punct {W : Window} (hW : S43.BoundedDisk W) (hq : q ∈ W) (hr : ∀ n, rationalPoint n ≠ q) :
    P201.Punct W (pull p q W) q (f p q) (g p q) where
  dir := hW
  qD := hq
  qr := hr
  hf := f_bij p q W
  hg := pull_bij p q W
  gf z hz := g_f p q hz.2
  fg z hz := f_g p q hz.1
  inf := tendsto_f p q
  inf' := tendsto_g p q
  ub := pull_compl_bdd p q hq
  uc := by
    obtain ⟨φ, hφ⟩ := hW.1
    have h := P201.compl_conn hφ ⟨pole, P201.pole_onSphere W⟩
    have e : pt '' (points (pull p q W))ᶜ = M p q ⁻¹' (onSphere W)ᶜ := by
      rw [← P201.ext_compl, sphere_pull p q hq]; rfl
    have h1 : IsPreconnected (pt '' (points (pull p q W))ᶜ) := by
      rw [e]; exact (M p q).isPreconnected_preimage.2 h.isPreconnected
    exact ⟨⟨p, fun h => ne_of_pull p q h rfl⟩,
      (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h1⟩
  un := by
    have hc := (P201.dirichlet_iff1.1 hW).1
    have h1 : IsPreconnected (P201.pn W q : Set ℂ) := P201.conn_punct W.isOpen hc.isPreconnected q
    have e : f p q '' (P201.pn W q : Set ℂ) = (pull p q W : Set ℂ) := (f_bij p q W).2.image_eq
    rw [← e]
    have hne : (P201.pn W q : Set ℂ).Nonempty := by
      obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open W.isOpen ⟨q, hq⟩
      exact ⟨_, hn, hr n⟩
    exact ⟨hne.image _, h1.image _ (f_bij p q W).1.continuousOn⟩

theorem pull_dirichlet {W : Window} (hW : S43.BoundedDisk W) (hq : q ∈ W)
    (hr : ∀ n, rationalPoint n ≠ q) : IsDirichletDomain (pull p q W) := by
  have P := punct p q hW hq hr
  refine Or.inr (P201.dirichlet_iff2.2 ⟨P.un, ⟨P.ub, P.uc⟩, ?_⟩)
  obtain ⟨w, hw⟩ : (points W)ᶜ.Nonempty := (P201.dirichlet_iff1.1 hW).2.2.nonempty
  have hwq : w ≠ q := fun e => hw (e ▸ hq)
  refine ⟨p, fun h => ne_of_pull p q h rfl, f p q w, fun h => hw ?_, (f_ne p q hwq).symm⟩
  have h2 : g p q (f p q w) ∈ W := h.2.1
  rwa [g_f p q hwq] at h2

/-- Away from the puncture the pulled window is bounded. -/
theorem pull_bdd {W : Window} (hq : q ∉ closure (points W)) : IsBounded (points (pull p q W)) := by
  have h : ∀ᶠ z in cobounded ℂ, g p q z ∈ (closure (points W))ᶜ :=
    (tendsto_g p q).eventually (isClosed_closure.isOpen_compl.mem_nhds hq)
  rw [isBounded_def]
  filter_upwards [h] with z hz hzW using hz (subset_closure hzW.2.1)

theorem pn_eq {W : Window} (hq : q ∉ W) : P201.pn W q = W :=
  TopologicalSpace.Opens.ext (sdiff_singleton_eq_self hq)

theorem pull_disk {W : Window} (hW : S43.BoundedDisk W) (hq : q ∉ closure (points W)) :
    S43.BoundedDisk (pull p q W) := by
  refine P38.boundedDisk_of_conformal (pull_bdd p q hq) (pull_bij p q W) ?_
  rw [pn_eq q fun h => hq (subset_closure h)]; exact hW

theorem pull_unif {W : Window} (hW : S43.BoundedDisk W) (hq : q ∉ closure (points W)) :
    IsUniformization (M p q) (onSphere (pull p q W)) (onSphere W) := by
  have hD := pull_disk p q hW hq
  refine ⟨hD.1.choose_spec.2.1, hW.1.choose_spec.2.1, ⟨?_, (M p q).injective.injOn, ?_⟩,
    (M p q).continuous.continuousOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (mem_pull p q).1 hz
  · rintro _ ⟨w, hw, rfl⟩
    have hne : w ≠ q := fun e => hq (e ▸ subset_closure hw)
    refine ⟨pt (f p q w), ⟨_, pull_f p q ⟨hw, hne⟩, rfl⟩, ?_⟩
    rw [pt_f p q hne, Homeomorph.apply_symm_apply]
  · rintro z hz -
    exact (diff_g p q).differentiableAt (isOpen_compl_singleton.mem_nhds (P201.mem_onSphere.1 hz).1)

end CriticalFK.P1121
