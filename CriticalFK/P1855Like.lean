import CriticalFK.P1855Match
import CriticalFK.P1855Swap
import CriticalFK.K13Law
import CriticalFK.K13Borel

/-! P1855: two explorations which look the same NEAR ONE CALLER. The two statements on charts which the proof needs are local versions of
`P1832.Gap6` and `P1832.Gap7`: same caller, same field on its region, same loops inside with the same bits at the outermost ones. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832

/-- The plane window of a region. -/
def onRegion (R : Set Sph) : Window := win (pt ⁻¹' R)

/-- Sides of loops strictly inside R which are callers. -/
def smaller (r : Tour) (R : Set Sph) : Set (Set Sph) := {Q | Q ⊂ R ∧ ∃ k, Met r.2.1 k ∧ (caller r.2.1 k).kind = 0 ∧ region r k = Q}

/-- n and n' are the same caller, with the same field, the same loops inside, and the same bits at the outermost loops inside. -/
structure Like (r r' : Tour) (n n' : ℕ) : Prop where
  same : SameCaller r r' n n'
  field : restrictField (onRegion (region r n)) (realField r.1) = restrictField (onRegion (region r n)) (realField r'.1)
  loops : smaller r (region r n) = smaller r' (region r n)
  bits : ∀ k k', SameCaller r r' k k' → (caller r.2.1 k).kind = 0 → region r k ⊂ region r n →
    (∀ Q ∈ smaller r (region r n), ¬region r k ⊂ Q) → (caller r.2.1 k).interiorSide = (caller r'.2.1 k').interiorSide

/-- The two charts of one caller give the same lengths and areas, and a point drawn by length in one is a point drawn by length in the other. -/
structure Sized (r r' : Tour) (n n' : ℕ) : Prop where
  size : SameSize r r' n n'
  mass : rim r.2.1 n univ = rim r'.2.1 n' univ
  move : ∃ τ : ℂ → ℂ, Measurable τ ∧ (S11.seedLaw 0 (rim r'.2.1 n')).map τ = S11.seedLaw 0 (rim r.2.1 n) ∧
    ∀ᵐ x ∂S11.seedLaw 0 (rim r'.2.1 n'), SamePoint r r' n n' (τ x) x

/-- Local version of `P1832.Gap6`: only the field ON THE REGION of the caller is compared. -/
def SizesLocal : Prop := Generic fun r r' => ∀ n n', SameCaller r r' n n' →
  restrictField (onRegion (region r n)) (realField r.1) = restrictField (onRegion (region r n)) (realField r'.1) → Sized r r' n n'

/-- Local version of `P1832.Gap7`: only loops and bits inside the caller are compared, and bits at the outermost loops only. -/
def BranchLocal : Prop := Generic fun r r' => ∀ n n', Like r r' n n' → SameEnds r r' n n' → ∀ k, SameBranch r r' n n' k

/-! ### Symmetry -/
variable {r r' : Tour} {n n' : ℕ}

theorem SameCaller.sym (h : SameCaller r r' n n') : SameCaller r' r n' n := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩
theorem SamePoint.sym {x x' : ℂ} (h : SamePoint r r' n n' x x') : SamePoint r' r n' n x' x := ⟨h.2.1,h.1,h.2.2.symm⟩
theorem SameCaller.reg (h : SameCaller r r' n n') : region r n = region r' n' := h.2.2.1

theorem Linked.sym (h : Linked r r' n n') : Linked r' r n' n := by
  refine ⟨SameCaller.sym h.same,⟨fun x y x' y' hx hy => ?_,fun A A' hA hA' e => ?_⟩,h.mass.symm,⟨SamePoint.sym h.ends.1,fun i => SamePoint.sym (h.ends.2 i)⟩,fun k => ?_⟩
  · exact (h.size.1 _ _ _ _ (SamePoint.sym hx) (SamePoint.sym hy)).symm
  · exact (h.size.2 _ _ hA' hA e.symm).symm
  · obtain ⟨h1,h2⟩ := h.branch k
    refine ⟨h1.symm,fun t s hj => ?_⟩
    obtain ⟨h3,h4⟩ := h2 t s (h1.symm ▸ hj)
    exact ⟨h3.symm,fun c c' hc hc' => ⟨(h4 c' c hc' hc).2.1,(h4 c' c hc' hc).1,(h4 c' c hc' hc).2.2.symm⟩⟩

theorem SameBit.sym (h : SameBit r r' n n') : SameBit r' r n' n := fun hs hk =>
  (h (SameCaller.sym hs) (hs.2.2.2.1 hk)).symm

/-- Two leading callers of one exploration with the same region and parity are equal. -/
theorem lead_unique {n m : ℕ} (hn : Lead r n) (hm : Lead r m) (hR : region r n = region r m)
    (hk : (caller r.2.1 n).kind = 0 ↔ (caller r.2.1 m).kind = 0) : n = m := by
  unfold Lead at hn hm
  rw [← hR, ← decide_eq_decide.2 hk] at hm
  exact names_unique hn hm

/-! ### The base of an exploration -/

/-- Marked sphere with height, and the base of the exploration. -/
abbrev Ground := Sphered × Base

/-- An idle exploration over a ground: for readings of the ground. -/
def bare (x : Ground) : Tour := ((fun _ => .inl (),(x.1,fun _ _ => false)),(withBase x.2,(OnePoint.infty : Sph)))
def groundOf (r : Tour) : Ground := (r.1.2.1,r.2.1.1)

theorem like_bare : Like r r' n n' ↔ Like (bare (groundOf r)) (bare (groundOf r')) n n' :=
  ⟨fun h => ⟨h.1,h.2,h.3,h.4⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩
theorem sized_bare : Sized r r' n n' ↔ Sized (bare (groundOf r)) (bare (groundOf r')) n n' :=
  ⟨fun h => ⟨h.1,h.2,h.3⟩,fun h => ⟨h.1,h.2,h.3⟩⟩
theorem lead_bare : Lead r n ↔ Lead (bare (groundOf r)) n := Iff.rfl

/-- The ends e, e' of two callers with charts q, q' are the same points of the sphere. -/
def Meet (q q' : S11.QuantumChart) (e e' : S11.CallerEndpoints) : Prop :=
  (e.1 ∈ S04.boundaryCircle ∧ e'.1 ∈ S04.boundaryCircle ∧ q.embed e.1 = q'.embed e'.1) ∧
    ∀ i, e.2 i ∈ S04.boundaryCircle ∧ e'.2 i ∈ S04.boundaryCircle ∧ q.embed (e.2 i) = q'.embed (e'.2 i)

/-- Ends of the caller n over the ground x. -/
def endLaw (x : Ground) (n : ℕ) : Measure S11.CallerEndpoints := S11.callerEndpointLaw (alone (withBase x.2)).1 0 n
def chartOf (x : Ground) (n : ℕ) : S11.QuantumChart := quantum (withBase x.2) n

instance (x : Ground) (n : ℕ) : IsProbabilityMeasure (endLaw x n) := P227.endpointLaw_prob 0 _

/-- Drawn ends in one chart are drawn ends in the other. -/
theorem ends_move {x y : Ground} {n m : ℕ} (h : Sized (bare y) (bare x) n m) :
    ∃ f : S11.CallerEndpoints → S11.CallerEndpoints, Measurable f ∧ (endLaw x m).map f = endLaw y n ∧
      ∀ᵐ e ∂endLaw x m, Meet (chartOf y n) (chartOf x m) (f e) e := by
  obtain ⟨τ,h1,h2,h3⟩ := h.move
  let νx : Measure ℂ := S11.seedLaw 0 (rim (bare x).2.1 m)
  let νy : Measure ℂ := S11.seedLaw 0 (rim (bare y).2.1 n)
  have h2' : νx.map τ = νy := h2
  have ex : endLaw x m = νx.prod (Measure.infinitePi fun _ : ℕ => νx) := rfl
  have ey : endLaw y n = νy.prod (Measure.infinitePi fun _ : ℕ => νy) := rfl
  have hq : Measurable fun (t : ℕ → ℂ) i => τ (t i) := measurable_pi_iff.2 fun i => h1.comp (measurable_pi_apply i)
  refine ⟨Prod.map τ fun t i => τ (t i),h1.prodMap hq,?_,?_⟩
  · rw [ex, ey, ← Measure.map_prod_map _ _ h1 hq, h2', Measure.infinitePi_map_pi (fun _ => νx) (f := fun _ => τ) fun _ => h1]
    simp only [h2']
  · have a1 : ∀ᵐ e ∂endLaw x m, SamePoint (bare y) (bare x) n m (τ e.1) e.1 := by
      rw [ex]; exact Measure.quasiMeasurePreserving_fst.ae h3
    have a2 : ∀ i, ∀ᵐ e ∂endLaw x m, SamePoint (bare y) (bare x) n m (τ (e.2 i)) (e.2 i) := fun i => by
      rw [ex]
      have h4 : (Measure.infinitePi fun _ : ℕ => νx).map (fun t => t i) = νx := Measure.infinitePi_map_eval (fun _ => νx) i
      have h5 : ∀ᵐ t ∂(Measure.infinitePi fun _ : ℕ => νx), SamePoint (bare y) (bare x) n m (τ (t i)) (t i) :=
        ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rw [h4]; exact h3)
      exact Measure.quasiMeasurePreserving_snd.ae h5
    filter_upwards [a1, ae_all_iff.2 a2] with e b1 b2
    exact ⟨b1,b2⟩

/-- The root point is drawn by the same law. -/
theorem point_move {x y : Ground} {n m : ℕ} (h : Sized (bare y) (bare x) n m) : pointLaw y.2 n = pointLaw x.2 m := by
  obtain ⟨τ,h1,h2,h3⟩ := h.move
  have hm (d : Base) (k : ℕ) : Measurable (quantum (withBase d) k).embed := P227.measurable_chart_embed.comp measurable_prodMk_left
  unfold pointLaw
  have h2' : (S11.seedLaw 0 (rim (withBase x.2) m)).map τ = S11.seedLaw 0 (rim (withBase y.2) n) := h2
  rw [← h2', Measure.map_map (hm _ _) h1]
  exact Measure.map_congr (h3.mono fun z hz => hz.2.2)

end CriticalFK.P1855
#print axioms CriticalFK.P1855.ends_move
#print axioms CriticalFK.P1855.Linked.sym
