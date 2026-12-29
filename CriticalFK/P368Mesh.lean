import CriticalFK.P368Flags
import CriticalFK.P368Concat
import Mathlib.Topology.Connected.Clopen

/-! P368. U9.mesh: face stars and edges are small, primal walks follow open tubes, drawn walks
which meet share a primal vertex. No hypotheses. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P368
open ST1 S17

variable {n : ℕ+} {X : Type*} [MetricSpace X] {M : PlanarMap n} {φ : FlagSphere M.val ≃ₜ X}

theorem mem_flagImage (t : Flag n) (p : Triangle) :
    φ (flagInclusion M.val t p) ∈ flagImage M φ t := ⟨p, rfl⟩

theorem mesh_nonneg {m : ℝ} (h : FlagMeshAt M φ m) : 0 ≤ m := by
  have := h (root n, false) _ (mem_flagImage _ (triangleCorner 0)) _
    (mem_flagImage _ (triangleCorner 0))
  rwa [dist_self] at this

theorem dist_centre {m : ℝ} (h : FlagMeshAt M φ m) {f : Face M.val} {x : X}
    (hx : x ∈ faceStar M φ f) : ∃ d : Dart n,
      (vertexGraph (faceRotation M.val)).connectedComponentMk d = f ∧
      dist x (φ (centre M.val d)) ≤ m := by
  simp only [faceStar, mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hx⟩ := hx
  refine ⟨faceDart t, ht, ?_⟩
  rw [← corner_two]
  exact h t _ hx _ (mem_flagImage _ _)

theorem dist_midpoint {m : ℝ} (h : FlagMeshAt M φ m) {t : Flag n} {x : X}
    (hx : x ∈ flagImage M φ t) : dist x (φ (midpoint M.val t.1.1)) ≤ m := by
  rw [← corner_one]
  exact h t _ hx _ (mem_flagImage _ _)

theorem edge_dist_midpoint {m : ℝ} (h : FlagMeshAt M φ m) {e : Edge n} {x : X}
    (hx : x ∈ primalEdgeImage M φ e) : dist x (φ (midpoint M.val e)) ≤ m := by
  obtain ⟨t, p, rfl, -, rfl⟩ := hx
  exact dist_midpoint h (mem_flagImage _ _)

theorem mesh_small {m : ℝ} (h : FlagMeshAt M φ m) :
    (∀ f, ∀ x ∈ faceStar M φ f, ∀ y ∈ faceStar M φ f, dist x y ≤ 2 * m) ∧
    (∀ e, ∀ x ∈ primalEdgeImage M φ e, ∀ y ∈ primalEdgeImage M φ e, dist x y ≤ 2 * m) := by
  constructor
  · intro f x hx y hy
    obtain ⟨d, hd, h1⟩ := dist_centre h hx
    obtain ⟨d', hd', h2⟩ := dist_centre h hy
    rw [centre_eq M.val (hd'.trans hd.symm)] at h2
    linarith [dist_triangle_right x y (φ (centre M.val d))]
  · intro e x hx y hy
    linarith [dist_triangle_right x y (φ (midpoint M.val e)), edge_dist_midpoint h hx,
      edge_dist_midpoint h hy]

/-! ### Walks along a connected set -/

variable (M φ) in
/-- The drawn vertex of a dart. -/
def P (d : Dart n) : X := φ (V M.val d)

theorem P_eq (d : Dart n) : P M φ d = primalVertexImage M φ d := rfl

theorem edge_curve (d : Dart n) : ∃ c : C(unitInterval, X), c 0 = P M φ d ∧
    c 1 = P M φ (edgeFlip n d) ∧ range c = primalEdgeImage M φ d.1 := by
  refine ⟨(⟨φ, φ.continuous⟩ : C(_, X)).comp (edgePath M.val d).toContinuousMap, ?_, ?_, ?_⟩
  · exact congrArg φ (edgePath M.val d).source
  · exact congrArg φ (edgePath M.val d).target
  · have : range ((⟨φ, φ.continuous⟩ : C(_, X)).comp (edgePath M.val d).toContinuousMap) =
        φ '' range (edgePath M.val d) := range_comp φ (edgePath M.val d)
    rw [this, edgePath_range]
    ext x
    constructor
    · rintro ⟨_, ⟨t, p, ht, hp, rfl⟩, rfl⟩
      exact ⟨t, p, ht, hp, rfl⟩
    · rintro ⟨t, p, ht, hp, rfl⟩
      exact ⟨_, ⟨t, p, ht, hp, rfl⟩, rfl⟩

abbrev PStep (M : PlanarMap n) (φ : FlagSphere M.val ≃ₜ X) (N : Set X) : X → X → Prop :=
  Along (P M φ) (fun d => P M φ (edgeFlip n d)) (fun d => primalEdgeImage M φ d.1) N

theorem reach_map {N : Set X} {u v : FlagSphere M.val}
    (h : Relation.ReflTransGen (Step M.val fun e => primalEdgeImage M φ e ⊆ N) u v) :
    Relation.ReflTransGen (PStep M φ N) (φ u) (φ v) := by
  refine h.lift φ ?_
  rintro a b ⟨d, hd, rfl, rfl⟩
  exact ⟨d, hd, rfl, rfl⟩

theorem edge_near {m r : ℝ} (h : FlagMeshAt M φ m) (hr : 2 * m ≤ r) {S : Set X} {x : X}
    (hx : x ∈ S) {t : Flag n} (ht : x ∈ flagImage M φ t) :
    primalEdgeImage M φ t.1.1 ⊆ {z | ∃ y ∈ S, dist z y ≤ r} := fun z hz =>
  ⟨x, hx, by linarith [dist_triangle_right z x (φ (midpoint M.val t.1.1)),
    edge_dist_midpoint h hz, dist_midpoint h ht]⟩

theorem triangle_compact : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · refine (Metric.isBounded_Icc (0 : ℝ × ℝ) 1).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    dsimp only at ha hb hab
    exact ⟨⟨ha, hb⟩, ⟨by simp only [Prod.fst_one]; linarith, by simp only [Prod.snd_one]; linarith⟩⟩

theorem flagImage_closed (t : Flag n) : IsClosed (flagImage M φ t) :=
  have := triangle_compact
  (isCompact_range (φ.continuous.comp (inclusion_continuous M.val t))).isClosed

theorem exists_flag (M : PlanarMap n) (φ : FlagSphere M.val ≃ₜ X) (x : X) :
    ∃ t, x ∈ flagImage M φ t := by
  obtain ⟨⟨t, p⟩, h⟩ := Quotient.exists_rep (φ.symm x)
  exact ⟨t, p, (congrArg φ h).trans (φ.apply_symm_apply x)⟩

/-- Two flags met by a connected set are joined by a primal walk near that set. -/
theorem reach_connected {m r : ℝ} (h : FlagMeshAt M φ m) (hr : 2 * m ≤ r) {S : Set X}
    (hS : IsPreconnected S) {t t' : Flag n} (ht : (S ∩ flagImage M φ t).Nonempty)
    (ht' : (S ∩ flagImage M φ t').Nonempty) :
    Relation.ReflTransGen (PStep M φ {z | ∃ y ∈ S, dist z y ≤ r}) (P M φ t.1) (P M φ t'.1) := by
  by_contra hn
  let N : Set X := {z | ∃ y ∈ S, dist z y ≤ r}
  let Good : Flag n → Prop := fun s =>
    Relation.ReflTransGen (PStep M φ N) (P M φ t.1) (P M φ s.1)
  have hcl : ∀ Q : Flag n → Prop, IsClosed (⋃ s ∈ {s | Q s}, flagImage M φ s) := fun Q =>
    (Set.toFinite _).isClosed_biUnion fun s _ => flagImage_closed s
  obtain ⟨x, hxS, hx1, hx2⟩ := isPreconnected_closed_iff.1 hS _ _ (hcl Good)
    (hcl fun s => ¬ Good s)
    (fun x _ => by
      obtain ⟨s, hs⟩ := exists_flag M φ x
      by_cases hg : Good s
      · exact Or.inl (mem_biUnion (show s ∈ {s | Good s} from hg) hs)
      · exact Or.inr (mem_biUnion (show s ∈ {s | ¬ Good s} from hg) hs))
    (by
      obtain ⟨x, hx, hxt⟩ := ht
      exact ⟨x, hx, mem_biUnion (show t ∈ {s | Good s} from .refl) hxt⟩)
    (by
      obtain ⟨x, hx, hxt⟩ := ht'
      exact ⟨x, hx, mem_biUnion (show t' ∈ {s | ¬ Good s} from hn) hxt⟩)
  simp only [mem_iUnion, exists_prop] at hx1 hx2
  obtain ⟨s, hs, p, rfl⟩ := hx1
  obtain ⟨s', hs', p', hp'⟩ := hx2
  refine hs' (Relation.ReflTransGen.trans hs (reach_map (reach_of_common M.val
    (φ.injective hp').symm fun q hq => edge_near h hr hxS ?_)))
  exact ⟨p, congrArg φ hq⟩

/-- The same with at least one edge. -/
theorem trans_connected {m r : ℝ} (h : FlagMeshAt M φ m) (hr : 2 * m ≤ r) {S : Set X}
    (hS : IsPreconnected S) {t t' : Flag n} (ht : (S ∩ flagImage M φ t).Nonempty)
    (ht' : (S ∩ flagImage M φ t').Nonempty) :
    Relation.TransGen (PStep M φ {z | ∃ y ∈ S, dist z y ≤ r}) (P M φ t.1) (P M φ t'.1) := by
  obtain ⟨x, hx, hxt⟩ := ht
  have he := edge_near h hr hx hxt
  refine Relation.TransGen.trans_left (.tail (.single ⟨t.1, he, rfl, rfl⟩)
    ⟨edgeFlip n t.1, he, rfl, rfl⟩) ?_
  have hflip : (fun d => P M φ (edgeFlip n d)) (edgeFlip n t.1) = P M φ t.1 :=
    congrArg (P M φ) (flip_flip t.1)
  rw [hflip]
  exact reach_connected h hr hS ⟨x, hx, hxt⟩ ht'

theorem drawsPrimal_of_draws {F : C(ℝ, X)} {L : ℕ} {d : ℕ → Dart n} (hL : 0 < L)
    (h : Draws (P M φ) (fun d => P M φ (edgeFlip n d)) (fun d => primalEdgeImage M φ d.1) F L d)
    (γ : C(unitInterval, X)) (hγ : ∀ s, γ s = F (L * s)) : DrawsPrimal M φ γ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let t : Fin (L + 1) → unitInterval := fun i => ⟨(i : ℕ) / (L : ℝ), by positivity, by
    rw [div_le_one hL']
    exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
  have ht : ∀ i, (L : ℝ) * (t i : ℝ) = (i : ℕ) := fun i => mul_div_cancel₀ _ hL'.ne'
  refine Or.inr ⟨L, fun i => d i, t, hL, ?_, ?_, ?_, ⟨d 0, ?_⟩, fun i => ⟨?_, ?_, ?_⟩,
    fun h0 => absurd h0 hL.ne'⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hL'.le
  · ext
    simp [t]
  · ext
    simp [t, hL'.ne']
  · rw [hγ, ← P_eq, ← (h 0 hL).1]
    simp
  · rw [hγ, ht]
    exact (h i i.2).1
  · rw [hγ, ht]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact (h i i.2).2.1
  · refine Eq.trans ?_ (h i i.2).2.2
    have hi : (L : ℝ) * (t i.castSucc : ℝ) = (i : ℕ) := ht _
    have hi' : (L : ℝ) * (t i.succ : ℝ) = (i : ℕ) + 1 := by
      rw [ht]
      simp
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨L * s, ⟨?_, ?_⟩, (hγ s).symm⟩
      · rw [← hi]
        exact mul_le_mul_of_nonneg_left hs.1 hL'.le
      · rw [← hi']
        exact mul_le_mul_of_nonneg_left hs.2 hL'.le
    · rintro ⟨s, hs, rfl⟩
      have h1 : (t i.castSucc : ℝ) ≤ s / L := by
        rw [le_div_iff₀ hL', mul_comm, hi]
        exact hs.1
      have h2 : s / L ≤ (t i.succ : ℝ) := by
        rw [div_le_iff₀ hL', mul_comm, hi']
        exact hs.2
      refine ⟨⟨s / L, (t i.castSucc).2.1.trans h1, h2.trans (t i.succ).2.2⟩, ⟨h1, h2⟩, ?_⟩
      rw [hγ]
      exact congrArg F (mul_div_cancel₀ _ hL'.ne')

/-- Topological tube following for one map, once `2 m ≤ r`. -/
theorem follow_tube {m r : ℝ} (h : FlagMeshAt M φ m) (hr : 2 * m ≤ r)
    {γ : C(unitInterval, X)} {p : PortInstruction X}
    (hf : Follows ⟨p.segments, (fun i => {x | Metric.closedBall x r ⊆ p.port i}),
      (fun i => {x | Metric.closedBall x r ⊆ p.tube i})⟩ γ) :
    ∃ γ' : C(unitInterval, X), DrawsPrimal M φ γ' ∧ Follows p γ' := by
  obtain ⟨t, hm, h0, h1, hport, htube⟩ := hf
  dsimp only at t hm h0 h1 hport htube
  have hm0 := mesh_nonneg h
  have hk : 0 < p.segments := by
    rcases Nat.eq_zero_or_pos p.segments with hz | hz
    · have : Fin.last p.segments = 0 := Fin.ext hz
      rw [this, h0] at h1
      exact absurd h1 zero_ne_one
    · exact hz
  let c : ℕ → Fin (p.segments + 1) := fun i => ⟨min i p.segments, by omega⟩
  have hc : ∀ i : Fin (p.segments + 1), c i = i := fun i =>
    Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2))
  choose f hfl using fun i => exists_flag M φ (γ (t (c i)))
  let S : ℕ → Set X := fun i => γ '' Icc (t (c i)) (t (c (i + 1)))
  have hct : ∀ i, t (c i) ≤ t (c (i + 1)) := fun i =>
    hm (show min i p.segments ≤ min (i + 1) p.segments by omega)
  have : Inhabited (Dart n) := ⟨root n⟩
  obtain ⟨F, d, T, hT0, hD, hu, hTn, hseg⟩ := stations (a := P M φ)
    (b := fun d => P M φ (edgeFlip n d)) (R := fun d => primalEdgeImage M φ d.1)
    edge_curve (fun i => P M φ (f i).1) (fun i => {z | ∃ y ∈ S i, dist z y ≤ r}) p.segments
    (fun i _ => trans_connected h hr (isPreconnected_Icc.image _ γ.continuous.continuousOn)
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (hct i)), hfl i⟩
      ⟨_, mem_image_of_mem _ (right_mem_Icc.2 (hct i)), hfl (i + 1)⟩)
  have hL : 0 < T p.segments := by
    have := (hseg 0 hk).1.trans_le (hTn 1 hk)
    omega
  have hL' : (0 : ℝ) < T p.segments := by exact_mod_cast hL
  let γ' : C(unitInterval, X) := ⟨fun s => F (T p.segments * s), by fun_prop⟩
  let τ : Fin (p.segments + 1) → unitInterval := fun i =>
    ⟨(T i : ℝ) / T p.segments, by positivity, by
      rw [div_le_one hL']
      exact_mod_cast hTn i (Nat.lt_succ_iff.1 i.2)⟩
  have hτ : ∀ i, (T p.segments : ℝ) * (τ i : ℝ) = T i := fun i => mul_div_cancel₀ _ hL'.ne'
  refine ⟨γ', drawsPrimal_of_draws hL hD γ' fun _ => rfl, τ, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.monotone_iff_le_succ.2 fun i => ?_
    refine div_le_div_of_nonneg_right ?_ hL'.le
    exact_mod_cast (hseg i i.2).1.le
  · ext
    simp [τ, hT0]
  · ext
    simp [τ, hL'.ne']
  · intro i
    refine hport i ?_
    change dist (F (T p.segments * τ i)) (γ (t i)) ≤ r
    rw [hτ, hu i (Nat.lt_succ_iff.1 i.2)]
    have h2 := hfl i
    rw [hc i] at h2
    have h3 : P M φ (f i).1 ∈ flagImage M φ (f i) := by
      rw [P, ← V_eq]
      exact mem_flagImage _ _
    linarith [h _ _ h3 _ h2]
  · intro i s hs
    have h1 : (T i : ℝ) ≤ T p.segments * s := by
      refine (hτ i.castSucc).symm.trans_le ?_
      exact mul_le_mul_of_nonneg_left hs.1 hL'.le
    have h2 : (T p.segments : ℝ) * s ≤ T (i + 1) := by
      have := hτ i.succ
      rw [Fin.val_succ] at this
      rw [← this]
      exact mul_le_mul_of_nonneg_left hs.2 hL'.le
    obtain ⟨_, ⟨s', hs', rfl⟩, hd⟩ := (hseg i i.2).2 _ ⟨h1, h2⟩
    have e1 : c i = i.castSucc := hc i.castSucc
    have e2 : c (i + 1) = i.succ := hc i.succ
    rw [e1, e2] at hs'
    exact htube i s' hs' hd

/-! ### Drawn walks which meet -/

theorem draws_cases {q : C(unitInterval, X)} (hq : DrawsPrimal M φ q) {x : X} (hx : x ∈ range q) :
    (∃ d, x = primalVertexImage M φ d) ∨
      ∃ e, x ∈ primalEdgeImage M φ e ∧ primalEdgeImage M φ e ⊆ range q := by
  obtain ⟨s, rfl⟩ := hx
  rcases hq with ⟨a, ha⟩ | ⟨L, d, t, hL, hm, h0, h1, -, hd, -⟩
  · exact Or.inl ⟨a, ha s⟩
  · right
    have key : ∀ k : ℕ, ∀ hk : k < L + 1, s ≤ t ⟨k, hk⟩ → ∃ i : Fin L,
        s ∈ Icc (t i.castSucc) (t i.succ) := by
      intro k
      induction k with
      | zero =>
        intro hk hs
        refine ⟨⟨0, hL⟩, ?_, hs.trans (hm (Nat.zero_le _))⟩
        change t 0 ≤ s
        rw [h0]
        exact s.2.1
      | succ k ih =>
        intro hk hs
        by_cases hs' : s ≤ t ⟨k, by omega⟩
        · exact ih _ hs'
        · exact ⟨⟨k, by omega⟩, (not_le.1 hs').le, hs⟩
    obtain ⟨i, hi⟩ := key L (Nat.lt_succ_self L) (by
      change s ≤ t (Fin.last L)
      rw [h1]
      exact s.2.2)
    refine ⟨(d i).1, ?_, ?_⟩
    · rw [← (hd i).2.2]
      exact mem_image_of_mem _ hi
    · rw [← (hd i).2.2]
      exact image_subset_range _ _

theorem common_vertex {p q : C(unitInterval, X)} (hp : DrawsPrimal M φ p)
    (hq : DrawsPrimal M φ q) (h : (range p ∩ range q).Nonempty) :
    ∃ d : Dart n, primalVertexImage M φ d ∈ range p ∩ range q := by
  obtain ⟨x, hxp, hxq⟩ := h
  rcases draws_cases hp hxp with ⟨d, rfl⟩ | ⟨e, he, hep⟩
  · exact ⟨d, hxp, hxq⟩
  rcases draws_cases hq hxq with ⟨d, rfl⟩ | ⟨e', he', heq⟩
  · exact ⟨d, hxp, hxq⟩
  obtain ⟨t, b, rfl, hb, rfl⟩ := he
  obtain ⟨t', b', rfl, hb', hx⟩ := he'
  rcases vertex_or_same_edge M.val hb (φ.injective hx) with h | h
  · refine ⟨t.1, ?_⟩
    rw [h] at hxp hxq
    exact ⟨hxp, hxq⟩
  · have hv : primalVertexImage M φ t.1 ∈ primalEdgeImage M φ t.1.1 :=
      ⟨(t.1, false), triangleCorner 0, rfl, by simp [barycentric, triangleCorner], rfl⟩
    exact ⟨t.1, hep hv, heq (h ▸ hv)⟩

/-- U9.mesh, exactly as stated. No hypotheses. -/
theorem U9_mesh_of : S17.U9_mesh := by
  refine ⟨fun X _ n M φ m h => mesh_small h, ?_, fun X _ n M φ p q hp hq h =>
    common_vertex hp hq h, fun T _ hT r => tendsto_const_nhds.div_atTop hT⟩
  intro X _ n M φ m hm hlim γ p hp
  obtain ⟨-, r, hr, hf⟩ := hp
  have h2 : Tendsto (fun j => 2 * m j) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  filter_upwards [h2.eventually (gt_mem_nhds hr)] with j hj
  exact follow_tube (hm j) hj.le hf

end CriticalFK.P368
