import CriticalFK.P201EvF
import CriticalFK.P201Arcs
import IGBlueprint.Lib.N51_2FinSfx

/-! P201: the nodes with one old boundary ray: their lines; every node has finitely many children below
which there are large final cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open CriticalFK.P25.Tr (rs)

/-- The side of the old boundary ray. -/
def sk : P25.Kd → Option Side
  | .P => none
  | .A1 => some .left
  | .A2 => some .left
  | .B1 => some .right
  | .B2 => some .right

theorem sk_ms {k : P25.Kd} {σ : Side} (h : sk k = some σ) : ms k = some σ.opp := by
  revert h; rcases k <;> rcases σ <;> simp [sk, ms, Side.opp]

theorem sk_P {k : P25.Kd} : sk k = none ↔ k = .P := by rcases k <;> simp [sk]

/-- The weights of the line. -/
def w1 : Side → ℝ
  | .left => -1
  | .right => 0

def w2 : Side → ℝ
  | .left => 0
  | .right => -1

theorem wt_w (σ : Side) : Wt (w1 σ) (w2 σ) := by cases σ <;> simp [Wt, w1, w2]

theorem w_touch (σ : Side) : σ.select (w1 σ) (w2 σ) < avoid 4 := by
  have : avoid 4 = 0 := by unfold avoid; norm_num
  rw [this]; cases σ <;> simp [Side.select, w1, w2]

theorem wt_sk {t : Ty} {σ : Side} (h : sk t.k = some σ) :
    wl (Xs.yl t) (Xs.ht t.x) (Pm.sg t.k) = w1 σ ∧ wr (Xs.yl t) (Xs.ht t.x) (Pm.sg t.k) = w2 σ := by
  have hl := lm4_pos
  have e : ∀ x, Xs.ht x = x := fun _ => rfl
  obtain ⟨k, x⟩ := t
  have a1 : (x + lm4 - x) / lm4 = 1 := by rw [add_sub_cancel_left, div_self hl.ne']
  have a2 : (x - lm4 - x) / lm4 = -1 := by rw [sub_sub_cancel_left, neg_div, div_self hl.ne']
  rcases k <;> rcases σ <;> simp only [sk, reduceCtorEq, Option.some.injEq] at h <;>
    simp only [wl, wr, Ps.yl, Ps.v1, Ps.v2, Pm.sg, e, sub_self, mul_zero, zero_div,
      one_mul, neg_one_mul, neg_div, a1, a2, w1, w2] <;> norm_num

variable {T : Tr} {τ : Nd → Ty} {B : ℝ}

/-- The line of a node which is not final. -/
theorem node_std (hT : Typed T Xs τ 0) {ν : Nd} (hl : ¬ Xs.Leaf (τ ν)) :
    T.S ν = std (Xs.yl (τ ν)) (Xs.ht (τ ν).x) (Pm.sg (τ ν).k) := (hT.S ν (Nat.zero_le _)).trans (St_Xs hl)

theorem node_side (hT : Typed T Xs τ 0) {ν : Nd} (hl : ¬ Xs.Leaf (τ ν)) {σ : Side} (hk : sk (τ ν).k = some σ) :
    (T.S ν).law = ln (w1 σ) (w2 σ) ∧ (∀ i, (T.S ν).ok i = oks (w1 σ) (w2 σ) i) ∧
      ∀ i, (T.S ν).kid i = kd (w1 σ) (w2 σ) i := by
  obtain ⟨e1, e2⟩ := wt_sk hk
  rw [node_std hT hl, ← e1, ← e2]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem sk_nonleaf {t : Ty} {σ : Side} (h : sk t.k = some σ) : ¬ Xs.Leaf t := fun hl => by
  rw [hl.1] at h; simp [sk] at h

/-- The child on the side of the old ray keeps the ray. -/
theorem sk_step (hT : Typed T Xs τ 0) {ν : Nd} {σ : Side} (hk : sk (τ ν).k = some σ) {i : Ix} (hi : i.1 = σ) :
    sk (τ (i :: ν)).k = some σ := by
  rw [hT.nx ν (Nat.zero_le _) i, show Xs.nx (τ ν) i.1 = _ from ite_eq_right (sk_nonleaf hk), hi]
  revert hk
  generalize τ ν = t
  obtain ⟨k, x⟩ := t
  rcases k <;> rcases σ <;> simp [sk, Ps.stp]

theorem sk_app (hT : Typed T Xs τ 0) {ν : Nd} {σ : Side} (hk : sk (τ ν).k = some σ) : ∀ {ι : Nd}, PL σ ι →
    sk (τ (ι ++ ν)).k = some σ
  | [], _ => hk
  | _ :: _, h => sk_step hT (sk_app hT hk h.tail.2) h.tail.1

/-- A child of a node with an old ray which has an old ray itself. -/
theorem sk_back (hT : Typed T Xs τ 0) {ν : Nd} {σ : Side} (hk : sk (τ ν).k = some σ) {i : Ix}
    (hi : (τ (i :: ν)).k ≠ .P) : i.1 = σ := by
  rw [hT.nx ν (Nat.zero_le _) i, show Xs.nx (τ ν) i.1 = _ from ite_eq_right (sk_nonleaf hk)] at hi
  revert hk hi
  generalize τ ν = t
  obtain ⟨k, x⟩ := t
  rcases k <;> rcases σ <;> rcases i.1 <;> simp [sk, Ps.stp]

/-- The nodes below which keep the ray. -/
theorem pure_sub (hT : Typed T Xs τ 0) (h : T.Ok B) {ν : Nd} {σ : Side} (hk : sk (τ ν).k = some σ) :
    Pure (sub T ν) σ (w1 σ) (w2 σ) := by
  refine ⟨fun κ hκ => ?_, fun κ hκ => ?_, fun κ hκ => ?_, ?_⟩
  · have := sk_app hT hk hκ
    exact (node_side hT (sk_nonleaf this) this).1
  · have := sk_app hT hk hκ
    exact (node_side hT (sk_nonleaf this) this).2.1
  · have := sk_app hT hk hκ
    exact (node_side hT (sk_nonleaf this) this).2.2
  · have hl := sk_nonleaf hk
    have hv := hT.vt ν (Nat.zero_le _)
    have hLG := ae_LG (Ps.fits hv hl)
    obtain ⟨e1, e2⟩ := wt_sk hk
    rw [show (std (Xs.yl (τ ν)) (Xs.ht (τ ν).x) (Pm.sg (τ ν).k)).law = ln (w1 σ) (w2 σ) by rw [← e1, ← e2]; rfl] at hLG
    filter_upwards [hLG] with c hc i j hij hi hj hs
    rw [← e1, ← e2] at hi hj ⊢
    exact hc.same i j hij hi hj hs

/-! ### Large kids -/

theorem Big.tail (h : T.Ok B) {r : ℝ} {ω : Om} {i : Ix} {ν : Nd} (hB : Big T Xs τ r ω (i :: ν)) : ω ∈ T.ex (i :: ν) ∧
    ∃ z ∈ V (T.ch (i :: ν) ω), ∃ z' ∈ V (T.ch (i :: ν) ω), r ≤ ‖F0 z - F0 z'‖ := by
  obtain ⟨l, hbd, z, hz, z', hz', hr⟩ := hB
  have h1 := on_sub h (⟨hbd.2, hz⟩ : T.on z (l ++ i :: ν) ω)
  have h2 := on_sub h (⟨hbd.2, hz'⟩ : T.on z' (l ++ i :: ν) ω)
  exact ⟨h1.1, z, h1.2, z', h2.2, hr⟩

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- **Finitely many large kids.** -/
theorem fin_kids (hT : Typed T Xs τ 0) (h : T.Ok B) {ω : Om} {ν : Nd} (hl : ¬ Xs.Leaf (τ ν))
    (hg : N4_5I.Good (ω ν)) {r : ℝ} (hr : 0 < r) : {i : Ix | Big T Xs τ r ω (i :: ν)}.Finite := by
  have hG := h.gd ν ω
  have hcK : IsCompact (closure half) := isClosed_closure.isCompact
  have hc : ContinuousOn (fun x => cayley (T.ch ν ω x)) (closure half) :=
    MoT.S26TR7.continuousOn_cayley.comp hG.cont fun _ hx => maps_cl hG hx
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hcK.uniformContinuousOn_of_continuous hc) r hr
  have hfin := MoT.S12G.small_comps hg (good3 hg) (half_pos hδ)
  set l := wl (Xs.yl (τ ν)) (Xs.ht (τ ν).x) (Pm.sg (τ ν).k)
  set r' := wr (Xs.yl (τ ν)) (Xs.ht (τ ν).x) (Pm.sg (τ ν).k)
  have hok : ∀ i, (T.S ν).ok i = oks l r' i := fun i => by rw [node_std hT hl]; rfl
  have hkid : ∀ i, (T.S ν).kid i = kd l r' i := fun i => by rw [node_std hT hl]; rfl
  refine Set.Finite.of_finite_image (f := fun i : Ix => V (kd l r' i (ω ν))) (hfin.subset ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨hex, z, hz, z', hz', hzz⟩ := Big.tail h hi
    have hoi : ω ν ∈ oks l r' i := by rw [← hok]; exact hex.2
    refine ⟨by show IsComp _ (V (kd l r' i (ω ν))); rw [V_kd hoi]; exact hoi.1.1.2.2.2.1, ?_⟩
    rw [h.V_cons, hkid] at hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', hw', rfl⟩ := hz'
    have hwH := (kd_gd i (ω ν)).V_sub hw
    have hwH' := (kd_gd i (ω ν)).V_sub hw'
    by_contra hcon
    have h1 : sdist (IGBlueprint.pt w) (IGBlueprint.pt w') ≤ sDiam (IGBlueprint.pt '' V (kd l r' i (ω ν))) :=
      N51_2Fin.le_diam ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    have h2 := (CurveBorel.dist_le_sdist _ _).trans (h1.trans (not_lt.1 hcon))
    have h3 := hu _ (subset_closure ⟨w, hwH, rfl⟩) _ (subset_closure ⟨w', hwH', rfl⟩) (by linarith)
    simp only [← Fn_eq hG hwH, ← Fn_eq hG hwH'] at h3
    rw [dist_eq_norm] at h3
    exact absurd hzz (not_le.2 h3)
  · intro i hi j hj e
    by_contra hij
    have hoi : ω ν ∈ oks l r' i := by rw [← hok]; exact (Big.tail h hi).1.2
    have hoj : ω ν ∈ oks l r' j := by rw [← hok]; exact (Big.tail h hj).1.2
    have h1 := kd_disj hij hoi hoj
    have e : V (kd l r' i (ω ν)) = V (kd l r' j (ω ν)) := e
    rw [e, disjoint_self] at h1
    have hne : (V (kd l r' j (ω ν))).Nonempty := ⟨_, _, I_mem_H, rfl⟩
    rw [show V (kd l r' j (ω ν)) = ∅ from h1] at hne
    exact not_nonempty_empty hne

end CriticalFK.P201
