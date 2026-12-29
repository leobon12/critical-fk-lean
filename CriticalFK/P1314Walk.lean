import CriticalFK.P1314Reader
import CriticalFK.P896Cuts

/-! P1314: raw paths and primal walks. A located address carries the half edge
of a flag; raw paths whose addresses are located are exactly the drawings of
valid walks with the same number of edges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1314
open I01

section Flags
variable {n : ℕ+} (σ : ST1.Rotation n)

theorem bary_two (t : ℝ) : ST1.barycentric (edgeTriangle t) 2 = 0 := by
  simp [ST1.barycentric, edgeTriangle]

theorem half_same (F G : ST1.Flag n) (h : F.1 = G.1) (t : ℝ) :
    ST1.flagInclusion σ F (edgeTriangle t) = ST1.flagInclusion σ G (edgeTriangle t) := by
  have key : ∀ d, ST1.flagInclusion σ (d, true) (edgeTriangle t) =
      ST1.flagInclusion σ (d, false) (edgeTriangle t) := fun d => by
    rw [← P368.side σ 2 (d, true) _ (bary_two t)]
    simp [ST1.across]
  obtain ⟨d, b⟩ := F
  obtain ⟨d', b'⟩ := G
  change d = d' at h
  subst h
  cases b <;> cases b' <;> first | rfl | exact key d | exact (key d).symm

theorem vertex_component {d d' : ST1.Dart n} (h : P368.V σ d = P368.V σ d') :
    (ST1.vertexGraph σ).connectedComponentMk d = (ST1.vertexGraph σ).connectedComponentMk d' := by
  have hstep : ∀ d, (ST1.vertexGraph σ).connectedComponentMk (σ d) =
      (ST1.vertexGraph σ).connectedComponentMk d := by
    intro d
    apply SimpleGraph.ConnectedComponent.eq.mpr
    by_cases h : d = σ d
    · rw [← h]
    · exact (SimpleGraph.Adj.reachable (G := ST1.vertexGraph σ) ⟨h, Or.inl rfl⟩).symm
  have key : ∀ F G : ST1.Flag n, P368.Chain σ (ST1.triangleCorner 0) F G →
      (ST1.vertexGraph σ).connectedComponentMk F.1 =
        (ST1.vertexGraph σ).connectedComponentMk G.1 := by
    intro F G hc
    induction hc with
    | rel F G hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi' with rfl | rfl | rfl
      · simp [ST1.barycentric, ST1.triangleCorner] at hi
      · obtain ⟨d, b⟩ := F
        cases b
        · simpa [ST1.across] using (hstep d).symm
        · simpa [ST1.across] using hstep (σ.symm d)
      · simp [ST1.across]
    | refl F => rfl
    | symm F G _ ih => exact ih.symm
    | trans F G H _ _ h1 h2 => exact h1.trans h2
  exact key _ _ (P368.chain_of_eq σ h).2

theorem half_mid {F G : ST1.Flag n}
    (h : ST1.flagInclusion σ F (edgeTriangle 1) = ST1.flagInclusion σ G (edgeTriangle 1)) :
    F.1.1 = G.1.1 := by
  rcases P368.vertex_or_same_edge σ (bary_two 1) h with h' | h'
  · have := (P368.chain_of_eq σ h').1
    have := congrArg (fun p : ST1.Triangle => p.val.1) this
    simp [ST1.triangleCorner] at this
  · exact h'

theorem half_ne (d : ST1.Dart n) (b b' : Bool) :
    ¬ ST1.flagInclusion σ (d, b) (edgeTriangle (1/2)) =
      ST1.flagInclusion σ (ST1.edgeFlip n d, b') (edgeTriangle (1/2)) := by
  intro h
  have key : ∀ F G : ST1.Flag n, P368.Chain σ (edgeTriangle (1/2)) F G → F.1 = G.1 := by
    intro F G hc
    induction hc with
    | rel F G hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi' with rfl | rfl | rfl
      · norm_num [ST1.barycentric, edgeTriangle] at hi
      · norm_num [ST1.barycentric, edgeTriangle] at hi
      · simp [ST1.across]
    | refl F => rfl
    | symm F G _ ih => exact ih.symm
    | trans F G H _ _ h1 h2 => exact h1.trans h2
  have := key _ _ (P368.chain_of_eq σ h).2
  obtain ⟨e, c⟩ := d
  cases c <;> simp [ST1.edgeFlip] at this

theorem flip_of_edge {d d' : ST1.Dart n} (h : d.1 = d'.1) (h' : d ≠ d') :
    d' = ST1.edgeFlip n d := by
  obtain ⟨e, c⟩ := d
  obtain ⟨e', c'⟩ := d'
  change e = e' at h
  subst h
  cases c <;> cases c' <;> simp_all [ST1.edgeFlip]

end Flags

section Walks
variable {k : ℕ} (x : FiniteSample k)
  (P : ST1.FlagSphere (ST1.representative x.1.1).1.val ≃ₜ ST1.Sphere) (R : Raw)

def Loc (a : Addr) (F : ST1.Flag (ST4.size k)) : Prop :=
  pres R a ∧ ∀ t, pos R a t =
    P (ST1.flagInclusion (ST1.representative x.1.1).1.val F (edgeTriangle t))

def dartCode (d : ST1.Dart (ST4.size k)) : DartCode := (d.1.val, d.2)

theorem dartCode_lt (d : ST1.Dart (ST4.size k)) : (dartCode d).1 < k+1 := d.1.isLt

theorem dartOf_code (d : ST1.Dart (ST4.size k)) : dartOf k (dartCode d) = d := by
  obtain ⟨e, b⟩ := d
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt e.isLt)) rfl

theorem dartOf_flip (d : DartCode) :
    dartOf k (flipCode d) = ST1.edgeFlip (ST4.size k) (dartOf k d) := by
  obtain ⟨d, b⟩ := d
  cases b <;> simp [dartOf, flipCode, ST1.edgeFlip]

theorem edge_zero (R : Raw) (e : Addr × Addr) : edge R e 0 = pos R e.1 0 := by
  simp [edge]

theorem sphere_zero (d : DartCode) : edgeSpherePoint x d 0 =
    P368.V (ST1.representative x.1.1).1.val (dartOf k d) := by
  have h : edgeSpherePoint x d 0 = P502.liftEdge x.1.1 d 0 := rfl
  rw [h]
  simp [P502.liftEdge, P368.V]

variable {x P R}

theorem loc_zero {a : Addr} {F : ST1.Flag (ST4.size k)} (h : Loc x P R a F) :
    pos R a 0 = P (P368.V (ST1.representative x.1.1).1.val F.1) := by
  rw [h.2, P502.edgeTriangle_zero, P368.V_eq]

theorem edge_eq {e : Addr × Addr} {F G : ST1.Flag (ST4.size k)} {d : DartCode}
    (hF : Loc x P R e.1 F) (hG : Loc x P R e.2 G) (h : F.1 = dartOf k d)
    (h' : G.1 = ST1.edgeFlip _ (dartOf k d)) (u : ℝ) :
    edge R e u = P (edgeSpherePoint x d u) := by
  unfold edge edgeSpherePoint
  by_cases hu : u ≤ 1/2
  · rw [ite_eq_left hu, ite_eq_left hu, hF.2]
    exact congrArg P (half_same _ _ _ h _)
  · rw [ite_eq_right hu, ite_eq_right hu, hG.2]
    exact congrArg P (half_same _ _ _ (by simpa [ST1.across] using h') _)

theorem curve_eq {s : Code} {w : WalkCode} (hn : s.2.length = w.steps.length)
    (h0 : edge R (fl s 0) 0 = P (edgeSpherePoint x (w.at 0) 0))
    (h1 : edge R (fl s s.2.length) 0 = P (edgeSpherePoint x (w.at w.steps.length) 0))
    (h : ∀ i, i < w.steps.length → ∀ u, edge R (fl s i) u = P (edgeSpherePoint x (w.at i) u)) :
    curve R s = fun t => P (walkSpherePoint x w t) := by
  have he : s.2.isEmpty = w.steps.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hn]
  funext t
  unfold curve walkSpherePoint
  rw [he]
  by_cases h2 : w.steps.isEmpty = true ∨ t ≤ 0
  · rw [ite_eq_left h2, ite_eq_left h2, h0]
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : 1 ≤ t
    · rw [ite_eq_left h3, ite_eq_left h3, h1]
    · rw [ite_eq_right h3, ite_eq_right h3, hn]
      push Not at h2 h3
      apply h
      have hN : (0:ℝ) < w.steps.length := by
        have : w.steps ≠ [] := by simpa [List.isEmpty_iff] using h2.1
        exact_mod_cast List.length_pos_iff.mpr this
      exact (Nat.floor_lt (by nlinarith [h2.2])).mpr (by nlinarith)

theorem walk_lift (w : WalkCode) : walkSpherePoint x w = P502.liftWalk x.1.1 w := by
  have hz : ∀ d, edgeSpherePoint x d 0 = P502.liftVertex x.1.1 d :=
    fun d => P502.liftEdge_zero x.1.1 d
  funext t
  unfold walkSpherePoint P502.liftWalk
  by_cases h : w.steps.isEmpty = true
  · rw [ite_eq_left (Or.inl h), ite_eq_left h, hz,
      P896.at_empty w (List.isEmpty_iff_length_eq_zero.mp h)]
  · rw [ite_eq_right h]
    by_cases h2 : t ≤ 0
    · rw [ite_eq_left (Or.inr h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (by tauto), ite_eq_right h2]
      by_cases h3 : 1 ≤ t
      · rw [ite_eq_left h3, ite_eq_left h3, hz]
      · rw [ite_eq_right h3, ite_eq_right h3]; rfl

theorem walk_continuous {w : WalkCode} (hw : w.Valid x) : Continuous (walkSpherePoint x w) := by
  rw [walk_lift]; exact P502.liftWalk_continuous x w hw

/-- The walk at a point of edge number i. -/
theorem walk_at (w : WalkCode) {i : ℕ} (hi : i < w.steps.length) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u < 1) : (i+u) / w.steps.length ∈ Icc (0:ℝ) 1 ∧
      walkSpherePoint x w ((i+u) / w.steps.length) = edgeSpherePoint x (w.at i) u := by
  have hN : (0:ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hi' : (i:ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hlt : (i+u) / w.steps.length < 1 := (div_lt_one hN).mpr (by linarith)
  refine ⟨⟨by positivity, hlt.le⟩, ?_⟩
  have he : ¬ w.steps.isEmpty = true := by
    rw [List.isEmpty_iff_length_eq_zero]; omega
  unfold walkSpherePoint
  by_cases hz : (i+u) / w.steps.length ≤ 0
  · have : i + u ≤ 0 := by
      by_contra hc
      exact absurd hz (not_le.mpr (div_pos (not_le.mp hc) hN))
    have hu : u = 0 := by linarith
    have hi1 : i = 0 := by exact_mod_cast (show (i:ℝ) = 0 by linarith)
    rw [ite_eq_left (Or.inr hz), hu, hi1]
  · rw [ite_eq_right (by tauto), ite_eq_right (not_le.mpr hlt), div_mul_cancel₀ _ hN.ne']
    have hf : ⌊(i:ℝ)+u⌋₊ = i := (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
    rw [hf, add_sub_cancel_left]

theorem walk_one (w : WalkCode) :
    walkSpherePoint x w 1 = edgeSpherePoint x (w.at w.steps.length) 0 := by
  unfold walkSpherePoint
  by_cases h : w.steps.isEmpty = true
  · rw [ite_eq_left (Or.inl h), List.isEmpty_iff_length_eq_zero.mp h]
  · rw [ite_eq_right (by simpa using h), ite_eq_left le_rfl]

end Walks
end CriticalFK.P1314
