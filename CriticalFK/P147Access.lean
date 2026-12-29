import CriticalFK.P147NoFinger
import CriticalFK.S05DefsBoundary

/-! Access filters supply genuine old-domain collars. These lemmas use the
access equality in L4.8, not just its equality of physical boundary points. -/

noncomputable section
open Set Filter Topology
open scoped NNReal

namespace CriticalFK.P147

/-- Equality of access filters transfers every neighborhood on the image side. -/
theorem access_collar {U W : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ}
    (h : Filter.map f (𝓝[U] a) = Filter.map g (𝓝[W] b))
    {V : Set ℂ} (hg : MapsTo g W V) : f ⁻¹' V ∈ 𝓝[U] a := by
  change V ∈ Filter.map f (𝓝[U] a)
  rw [h]
  change g ⁻¹' V ∈ 𝓝[W] b
  exact Filter.mem_of_superset self_mem_nhdsWithin hg

/-- The exact `primeAccess` version used for inherited prefix and aperture arcs. -/
theorem primeAccess_collar {f g : ℂ → ℂ} {a b : ℂ}
    (h : S05.primeAccess f a = S05.primeAccess g b) :
    f ⁻¹' (g '' IGBlueprint.D) ∈ 𝓝[IGBlueprint.D] a :=
  access_collar h (mapsTo_image g IGBlueprint.D)

/-- L4.8's protected-prefix clause gives an actual collar at every inherited
old access, even if the physical boundary is not a Jordan curve. -/
theorem prefix_inheritance_collars {e : S05.E} {S : ℕ → ℝ≥0}
    (h : S05.PrefixInheritance e S) {n : ℕ} {i : Bool} {t : ℝ≥0} {hgt η : ℝ}
    (ht : S05.Survives e t) (hh : 0 < hgt)
    (hp : S05.Protected e.lengths i (S n) t hgt η)
    {a : S05.Component S05.D} (ha : e.remaining (S n) = some a)
    {u : ℝ≥0} (hu : u ∈ Icc (S n) t) :
    ∃ b, e.remaining u = some b ∧
      ∀ q ∈ Icc 0 hgt,
        a.chart ⁻¹' (b.chart '' IGBlueprint.D) ∈ 𝓝[IGBlueprint.D] (a.prime i q) := by
  obtain ⟨b, hb, hab, _⟩ := h n i t hgt η ht hh hp a ha u hu
  exact ⟨b, hb, fun q hq => primeAccess_collar (hab q hq).2.symm⟩

/-- The separate old-boundary exclusion supplied by the same prefix clause.
This concerns the trace in the pre-state disk, so it does not incorrectly
exclude visits from another physical access at a cut point. -/
theorem prefix_excludes_trace_closure {e : S05.E} {S : ℕ → ℝ≥0}
    (h : S05.PrefixInheritance e S) {n : ℕ} {i : Bool} {t : ℝ≥0} {hgt η : ℝ}
    (ht : S05.Survives e t) (hh : 0 < hgt)
    (hp : S05.Protected e.lengths i (S n) t hgt η)
    {a : S05.Component S05.D} (ha : e.remaining (S n) = some a)
    {u : ℝ≥0} (hu : u ∈ Icc (S n) t) {q : ℝ} (hq : q ∈ Icc 0 hgt) :
    a.prime i q ∉ closure (IGBlueprint.D ∩ a.chart ⁻¹'
      (e.geometry.full '' Ioc (e.geometry.complete (S n)) (e.geometry.complete u))) := by
  obtain ⟨b, _, _, hdis, _⟩ := h n i t hgt η ht hh hp a ha u hu
  exact Set.disjoint_left.1 hdis (mem_image_of_mem _ hq)

/-- The negative-aperture clause supplies the second kind of retained collar:
the old access now belongs to the terminal cut disk instead of the post disk. -/
theorem negative_aperture_collar {e : S05.E} {S : ℕ → ℝ≥0}
    (h : S05.ApertureInheritance e S) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hc : e.offspring k = some c) (hs : S05.Survives e c.time)
    (hneg : c.positive = false) {n : ℕ} {a : S05.Component S05.D} {q : ℝ}
    (hn : S n < c.time) (ha : e.remaining (S n) = some a) (hq : 0 < q)
    (hqold : q < S05.sideValue (e.lengths.val (S n)) c.side)
    (hqa : q ∈ S05.aperture e.lengths c.side c.time)
    (hqbetween : S05.StrictBetween e.lengths c.side (S n) c.time q) :
    a.chart ⁻¹' (c.chart '' IGBlueprint.D) ∈ 𝓝[IGBlueprint.D] (a.prime c.side q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hlast⟩ := h k c hc hs
  exact primeAccess_collar (hlast hneg n a q hn ha hq hqold hqa hqbetween).2

/-- Retained image access produces a collar in the pre-state coordinates.
Univalence is used only to pull the retained image back into the retained set. -/
theorem access_retains_domain_collar {U V W : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ}
    (hf : InjOn f U) (hVU : V ⊆ U)
    (haccess : Filter.map f (𝓝[U] a) = Filter.map g (𝓝[W] b))
    (hg : g '' W ⊆ f '' V) : V ∈ 𝓝[U] a := by
  have hc := access_collar haccess (mapsTo_image g W |>.mono_right hg)
  apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hc)
  rintro x ⟨hxU, y, hyV, hxy⟩
  have : y = x := hf (hVU hyV) hxU hxy
  simpa only [this] using hyV

/-- The planar no-finger statement with access-filter data. This is the form
which permits using either a protected post-disk prefix or an inherited
negative-cut aperture at each old access. -/
theorem protected_access_no_finger {U V : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f U)
    (hinj : InjOn f U) (hV : IsOpen V) (hVU : V ⊆ U) (p : ℂ) (r : ℝ)
    (hnew : ∀ q ∈ U, q ∈ frontier V → dist (f q) p ≤ r)
    (haccess : ∀ q ∈ frontier U, r < dist (f q) p →
      ∃ (g : ℂ → ℂ) (W : Set ℂ) (b : ℂ),
        Filter.map f (𝓝[U] q) = Filter.map g (𝓝[W] b) ∧ g '' W ⊆ f '' V) :
    U ∩ f ⁻¹' (Metric.closedBall p r)ᶜ ⊆ V := by
  apply protected_collar_no_finger hU hUb hf hV p r hnew
  intro q hq hqr
  obtain ⟨g, W, b, heq, hg⟩ := haccess q hq hqr
  exact access_retains_domain_collar hinj hVU heq hg

#print axioms access_collar
#print axioms primeAccess_collar
#print axioms prefix_inheritance_collars
#print axioms prefix_excludes_trace_closure
#print axioms negative_aperture_collar
#print axioms access_retains_domain_collar
#print axioms protected_access_no_finger

end CriticalFK.P147
