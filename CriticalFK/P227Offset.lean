import CriticalFK.P227Height
import CriticalFK.P223Inject

/-! Two callers with the same restricted pattern: if their fields differ by a constant in the
window, the constant is the difference of their means. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P214

variable {V : Window} {C C' : UnroutedCaller}

def hl (C : UnroutedCaller) : Layer := halfLayer C.node.domain C.node.mean C.node.field

theorem stage_zero (h : frontier (points C.node.domain) ⊆ (hl C).trace) : stageTrace C 0 = (hl C).trace := by
  have e : (frontier (points C.node.domain) ∪ ⋃ a : List ℕ, ⋃ (_ : a.length < 1),
      ⋃ (_ : (sweepNode C.node.domain C.node.mean C.node.field a).present = true ∧
        (sweepNode C.node.domain C.node.mean C.node.field a).active = true),
        (halfLayer (sweepNode C.node.domain C.node.mean C.node.field a).domain
          (sweepNode C.node.domain C.node.mean C.node.field a).mean
          (sweepNode C.node.domain C.node.mean C.node.field a).field).trace) = (hl C).trace := by
    refine Subset.antisymm (union_subset h ?_) fun x hx => Or.inr ?_
    · refine iUnion_subset fun a => iUnion_subset fun ha => iUnion_subset fun _ => ?_
      obtain rfl : a = [] := List.length_eq_zero_iff.1 (by omega)
      exact Subset.rfl
    · exact mem_iUnion.2 ⟨[], mem_iUnion₂.2 ⟨by simp, ⟨rfl, rfl⟩, hx⟩⟩
  show closure _ = _
  exact (congrArg closure e).trans (hl C).closed.isClosed.closure_eq

/-- The parts of the pattern which are read here. -/
theorem pattern_read {o o' : DepthOrigins} (f : Fine V C.node.domain C.node.mean C.node.field)
    (f' : Fine V C'.node.domain C'.node.mean C'.node.field) (h : restrictCaller C V o = restrictCaller C' V o') :
    points C.node.domain ∩ points V = points C'.node.domain ∩ points V ∧
    (hl C).trace ∩ points V = (hl C').trace ∩ points V ∧
    ∀ n, rationalPoint n ∈ points C.node.domain ∩ points V → rationalPoint n ∉ (hl C).trace →
      layerMean C.node.domain (hl C) (rationalPoint n) - C.node.mean * heightGap =
        layerMean C'.node.domain (hl C') (rationalPoint n) - C'.node.mean * heightGap := by
  have hD : points C.node.domain ∩ points V = points C'.node.domain ∩ points V := by
    have h1 := congrArg (fun p : CellPattern => points p.domain) h
    have e : ∀ B : UnroutedCaller, ∀ q, points (restrictCaller B V q).domain = points B.node.domain ∩ points V :=
      fun B q => (B.node.domain.isOpen.inter V.isOpen).interior_eq
    simpa only [e] using h1
  have hL := congrFun (congrArg CellPattern.layers h) 0
  have hL : localLayer C V 0 = localLayer C' V 0 := hL
  have hT : closure ((hl C).trace ∩ points V) = closure ((hl C').trace ∩ points V) := by
    have h1 := congrArg Layer.trace hL
    have e : ∀ B : UnroutedCaller, (localLayer B V 0).trace = closure (stageTrace B 0 ∩ points V) := fun B => rfl
    rwa [e, e, stage_zero f.1.1, stage_zero f'.1.1] at h1
  have hcl : ∀ A : Layer, closure (A.trace ∩ points V) ∩ points V = A.trace ∩ points V := fun A => by
    refine Subset.antisymm (fun x hx => ⟨?_, hx.2⟩) fun x hx => ⟨subset_closure hx, hx.2⟩
    have := closure_mono (inter_subset_left : A.trace ∩ points V ⊆ A.trace) hx.1
    exact A.closed.isClosed.closure_eq.subset this
  have hT' : (hl C).trace ∩ points V = (hl C').trace ∩ points V := by rw [← hcl, hT, hcl]
  refine ⟨hD, hT', fun n hn hA => ?_⟩
  have h1 := congrFun (congrArg Layer.label hL) n
  have e : ∀ B : UnroutedCaller, (localLayer B V 0).label n = if rationalPoint n ∈ (points V ∩ points B.node.domain) \ stageTrace B 0
      then stageMean B 0 (rationalPoint n) else 0 := fun B => rfl
  have hn' : rationalPoint n ∈ points C'.node.domain ∩ points V := hD ▸ hn
  have hA' : rationalPoint n ∉ (hl C').trace := fun h => hA (hT'.superset ⟨h, hn.2⟩).1
  rw [e, e, ite_eq_left ⟨⟨hn.2, hn.1⟩, by rw [stage_zero f.1.1]; exact hA⟩,
    ite_eq_left ⟨⟨hn.2, hn'.1⟩, by rw [stage_zero f'.1.1]; exact hA'⟩] at h1
  have e2 : ∀ B : UnroutedCaller, ∀ z, stageMean B 0 z = layerMean B.node.domain (hl B) z - B.node.mean * heightGap :=
    fun B z => by simp only [stageMean, hl]; simp
  rwa [e2, e2] at h1

/-- The mean of a layer is constant on connected sets off the layer. -/
theorem mean_conn {D : Window} {A : Layer} {S : Set ℂ} (hS : IsPreconnected S) (hD : S ⊆ points D \ A.trace)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : layerMean D A z = layerMean D A w := by
  obtain ⟨n, hn, hzn⟩ := P201.exists_idx (W := P201.off D A) (z := z) (hD hz)
  have hc : CellIndex D A n := (P201.cellIndex_iff _ _ _).2 hn
  have hsub : S ⊆ points (cell D A n) := by
    rw [P202.points_cell hc]
    have h1 : connectedComponentIn (points D \ A.trace) z = connectedComponentIn (points D \ A.trace) (rationalPoint n) :=
      (connectedComponentIn_eq hzn).symm
    rw [← h1]
    exact hS.subset_connectedComponentIn hz hD
  rw [P202.layerMean_of_mem (hsub hz), P202.layerMean_of_mem (hsub hw)]

/-- A layer which enters the window enters it inside the caller. -/
theorem enters (f : Fine V C.node.domain C.node.mean C.node.field) (h : ((hl C).trace ∩ points V).Nonempty) :
    ((hl C).trace ∩ (points C.node.domain ∩ points V)).Nonempty := by
  obtain ⟨x, hxA, hxV⟩ := h
  by_cases hxD : x ∈ points C.node.domain
  · exact ⟨x, hxA, hxD, hxV⟩
  by_contra hne
  have hfr : x ∈ frontier (points C.node.domain) := by
    exact ⟨f.1.2.1 hxA, fun h => hxD (interior_subset h)⟩
  obtain ⟨i, hi, hiV⟩ := P201.exists_bl V.isOpen hxV
  obtain ⟨j, hj⟩ := P223.exists_rtouch hfr hi
  obtain ⟨q, ρ, hρ, -, hball, -⟩ := hj 0
  have hP : points (P223.piece C.node.domain i j) ⊆ points C.node.domain ∩ points V := fun z hz => by
    have h1 : z ∈ C.node.domain ⊓ P201.bl i := P201.cmp_le _ _ hz
    exact ⟨h1.1, hiV h1.2⟩
  have hq : rationalPoint q ∈ points (P223.piece C.node.domain i j) := hball (mem_ball_self (by exact_mod_cast hρ))
  have hoff : points (P223.piece C.node.domain i j) ⊆ points C.node.domain \ (hl C).trace := fun z hz =>
    ⟨(hP hz).1, fun h => hne ⟨z, h, hP hz⟩⟩
  obtain ⟨n, hn, hqn⟩ := P201.exists_idx (W := P201.off C.node.domain (hl C)) (z := rationalPoint q) (hoff hq)
  have hc : CellIndex C.node.domain (hl C) n := (P201.cellIndex_iff _ _ _).2 hn
  refine f.1.2.2.2.1 ⟨i, j, n, hj, hc, fun z hz => ?_⟩
  show z ∈ points (cell C.node.domain (hl C) n)
  rw [P202.points_cell hc]
  have h1 : connectedComponentIn (points C.node.domain \ (hl C).trace) (rationalPoint q) =
      connectedComponentIn (points C.node.domain \ (hl C).trace) (rationalPoint n) := (connectedComponentIn_eq hqn).symm
  rw [← h1]
  have hpre : IsPreconnected (points (P223.piece C.node.domain i j)) := isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponentIn hq hoff hz

/-- **The offset of two callers with one local pattern.** -/
theorem offset_eq {o o' : DepthOrigins} (f : Fine V C.node.domain C.node.mean C.node.field)
    (f' : Fine V C'.node.domain C'.node.mean C'.node.field) (h : restrictCaller C V o = restrictCaller C' V o')
    (hm : ((hl C).trace ∩ points V).Nonempty) {κ : ℝ}
    (hf : ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points C.node.domain ∩ points V →
      P211.ev C.node.domain φ C.node.field = P211.ev C'.node.domain φ C'.node.field + κ * mass φ) :
    κ = (C.node.mean - C'.node.mean) * heightGap := by
  obtain ⟨hD, hT, hl'⟩ := pattern_read f f' h
  have hT2 : (hl C).trace ∩ (points C.node.domain ∩ points V) = (hl C').trace ∩ (points C.node.domain ∩ points V) := by
    ext x
    exact ⟨fun hx => ⟨(hT.subset ⟨hx.1, hx.2.2⟩).1, hx.2⟩, fun hx => ⟨(hT.superset ⟨hx.1, hx.2.2⟩).1, hx.2⟩⟩
  refine height_eq f.2 f'.2 hD hT2 (enters f hm) hf fun φ hφ => ?_
  -- the two means differ by a constant off the layer
  have key : ∀ z ∈ points C.node.domain ∩ points V, z ∉ (hl C).trace →
      layerMean C.node.domain (hl C) z = layerMean C'.node.domain (hl C') z + (C.node.mean - C'.node.mean) * heightGap := by
    intro z hz hA
    have ho : IsOpen ((points C.node.domain ∩ points V) \ (hl C).trace) :=
      (C.node.domain.isOpen.inter V.isOpen).sdiff (hl C).closed.isClosed
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 ho z ⟨hz, hA⟩
    obtain ⟨n, hn⟩ := P201.rat_dense (z := z) hε
    have hc := (convex_ball z ε).isPreconnected
    have h1 := mean_conn (D := C.node.domain) (A := hl C) hc (fun w hw => ⟨(hs hw).1.1, (hs hw).2⟩) (mem_ball_self hε) hn
    have h2 := mean_conn (D := C'.node.domain) (A := hl C') hc (fun w hw => ⟨(hD.subset (hs hw).1).1, fun h =>
      (hs hw).2 (hT.superset ⟨h, (hs hw).1.2⟩).1⟩) (mem_ball_self hε) hn
    have h3 := hl' n (hs hn).1 (hs hn).2
    rw [h1, h2]; linarith
  have hnull : volume ((hl C).trace ∩ points C.node.domain) = 0 := f.1.2.2.1
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), layerMean C.node.domain (hl C) z * φ z =
      layerMean C'.node.domain (hl C') z * φ z + (C.node.mean - C'.node.mean) * heightGap * φ z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    by_cases h0 : φ z = 0
    · rw [h0]; ring
    · have h1 := hφ (subset_tsupport _ h0)
      rw [key z h1 fun h => hz ⟨h, h1.1⟩]; ring
  have hint2 : Integrable fun z => (C.node.mean - C'.node.mean) * heightGap * φ z := (P209.test_integrable φ).const_mul _
  show ∫ z, layerMean C.node.domain (hl C) z * φ z = (∫ z, layerMean C'.node.domain (hl C') z * φ z) + _
  have hint1 : Integrable fun z => layerMean C'.node.domain (hl C') z * φ z := f'.1.2.2.2.2.integrable φ
  rw [integral_congr_ae hae, integral_add hint1 hint2, integral_const_mul]; rfl

end CriticalFK.P227
#print axioms CriticalFK.P227.offset_eq
