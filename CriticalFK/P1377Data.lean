import CriticalFK.P1377Nets

/-! P1377: concrete probes and fixed primary face tracks. All probes use the
original embedded disk and its own inherited target reader. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1377
open I01 S48

/-- The physical edge at an entry of a caller's list. Including both darts
with this occurrence label makes the convention agree with `activeEdgeTrace`. -/
def targetEdge {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (n : ℕ) :
    Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  ⋃ t, ⋃ (_ : c.targetAt x n = some t),
    ⋃ a : S03.DiskDart c.disk.filling.2,
      ⋃ (_ : sideNumber (c.disk.dart a) = t),
        tutteSideTrace (ST1.representative x.1.1) (c.disk.dart a)

def targetCell (p : PrimaryData Unit) (A : S12.Address) (n j : ℕ) :
    Set ST1.Sphere :=
  match finiteCaller (p.finite j ()) A with
  | none => ∅
  | some c => p.placement () j '' targetEdge (p.finite j ()).2.1 c n

theorem targetEdge_subset_cell {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (n : ℕ) :
    targetEdge x c n ⊆ c.disk.cell := by
  intro q hq
  simp only [targetEdge, mem_iUnion] at hq
  obtain ⟨t, _, a, _, hq⟩ := hq
  exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a, hq⟩))

theorem targetCell_subset (p : PrimaryData Unit) (A : S12.Address) (n j : ℕ) :
    targetCell p A n j ⊆ finitePrimaryCell p () j A := by
  unfold targetCell finitePrimaryCell
  cases finiteCaller (p.finite j ()) A with
  | none => exact Subset.rfl
  | some c => exact image_mono (targetEdge_subset_cell _ c n)

def FreshAt (p : PrimaryData Unit) (A : S12.Address) : Prop :=
  ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ()) A = some c ∧ c.fresh = true

/-- A pointwise problem: every individual target edge of a fixed fresh
primary caller has a Cauchy placement. No face selector occurs here. -/
def TargetsCauchy (p : PrimaryData Unit) : Prop :=
  ∀ A, FreshAt p A → ∀ n, SetCauchy (targetCell p A n)

abbrev FacePanels (p : PrimaryData Unit) :=
  ∀ j, RingPanel (ST1.representative (p.finite j ()).2.1.1.1)

/-- One exposed face, identified by its parent AND its detached primary
child. Times and dart types may vary with the finite sample. -/
def FixedFace (p : PrimaryData Unit) (A B : S12.Address) (R : FacePanels p) : Prop :=
  (∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun j => ((R j).outer : ℝ) / p.scale j)
    atTop (𝓝 ρ)) ∧
  ∀ᶠ j in atTop, ∃ l z e c side runs,
    finiteCaller (p.finite j ()) A = some c ∧
    requestState (p.finite j ()) A l = some z ∧
    (requestTrace (p.finite j ()) A)[l]? = some e ∧
    e.step = .face side runs ∧
    finiteCaller (p.finite j ()) B = some (detachedCaller (p.finite j ()).2.1 c e) ∧
    R j = facePanel (p.finite j ()).2.1 z e

theorem fixedFace_fresh {p : PrimaryData Unit} {A B : S12.Address}
    {R : FacePanels p} (h : FixedFace p A B R) : FreshAt p B := by
  filter_upwards [h.2] with j hj
  obtain ⟨l, z, e, c, side, runs, _, _, _, he, hB, _⟩ := hj
  refine ⟨_, hB, ?_⟩
  simp [detachedCaller, he, freshCaller]

def faceSlice (p : PrimaryData Unit) (R : FacePanels p) (u v : ℝ)
    (j : ℕ) : Set ST1.Sphere :=
  p.placement () j '' (R j).slice ⌊((R j).outer : ℝ) * u⌋₊
    ⌊((R j).outer : ℝ) * v⌋₊

theorem faceSlice_whole (p : PrimaryData Unit) (R : FacePanels p) (j : ℕ) :
    faceSlice p R 0 1 j = p.placement () j '' (R j).slice 0 (R j).outer := by
  simp [faceSlice]

/-- For a fixed face, dense entries of its fresh child's target list give
a common finite net for each fixed nonempty interval of outer bases. -/
def FacesCovered (p : PrimaryData Unit) : Prop :=
  ∀ A B R, FixedFace p A B R → ∀ u v : ℝ,
    0 ≤ u → u < v → v ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset ℕ, ∀ᶠ j in atTop,
        Near ε (faceSlice p R u v j) (probeUnion (targetCell p B) F j)

/-- Chronological names resolve to primary parents and children. This
contains no spatial convergence or covering conclusion. -/
def FacesResolved (p : PrimaryData Unit) : Prop :=
  ∀ h m, P1179.EventuallyValid p h m → ∀ i r,
    (mosaicRequests h)[i]? = some r → P1179.observationKind r = 4 →
    ∃ A B R u v, FixedFace p A B R ∧ 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      ∀ᶠ j in atTop, P1179.observationCell p h m i j = faceSlice p R u v j

/-- Exact outer quantifiers of P1179's assertion, shared by the three
independent obligations. The exceptional event is on the fan sample space. -/
def SeenProperty (C : PrimaryData Unit → Prop) : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L,
      P660.Seen Φ P x q e H L →
      ExplorationMesh (P660.oneData P x H L) →
      PrimaryRequests (P660.oneData P x H L) →
      C (P660.oneData P x H L)

theorem caseCauchy_of_targets (p : PrimaryData Unit)
    (ht : TargetsCauchy p) (hc : FacesCovered p) (hr : FacesResolved p) :
    P1179.CaseCauchy p 4 := by
  intro h
  apply Eventually.of_forall
  intro m hv i r hi hk
  obtain ⟨A, B, R, u, v, hR, hu, huv, hv, he⟩ := hr h m hv i r hi hk
  have hf := fixedFace_fresh hR
  have hs : SetCauchy (faceSlice p R u v) :=
    cauchy_of_probes _ (targetCell p B) (fun _ => True)
      (fun n _ => ht B hf n) (fun ε hε => by
        obtain ⟨F, hF⟩ := hc A B R hR u v hu huv hv ε hε
        exact ⟨F, fun _ _ => trivial, hF⟩)
  exact setCauchy_congr he hs

end CriticalFK.P1377
#print axioms CriticalFK.P1377.caseCauchy_of_targets
