import CriticalFK.P73ComponentPair

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p q r : ℕ} {T : Decorated n}

theorem bridge_enc_of_components (D : Disk q) (E : Disk r)
    (hs : ¬ (clusterGraph T.1.val (bridgeRetained n)).Reachable
      (edgeFlip n (root n)) (root n))
    (hc : ∀ x, (clusterGraph T.1.val (bridgeRetained n)).Reachable (edgeFlip n (root n)) x ∨
      (clusterGraph T.1.val (bridgeRetained n)).Reachable (root n) x)
    (cD : CapEncoding D (pointedRotation T.1.val (bridgeRetained n) (edgeFlip n (root n)))
      (pointedFlip T.1.val (bridgeRetained n) (edgeFlip n (root n)))
      (fun x => x.val.1 ∈ T.2) ⟨edgeFlip n (root n), .rfl⟩)
    (cE : CapEncoding E (pointedRotation T.1.val (bridgeRetained n) (root n))
      (pointedFlip T.1.val (bridgeRetained n) (root n))
      (fun x => x.val.1 ∈ T.2) ⟨root n, .rfl⟩) :
    Nonempty (P72.Enc T (bridgeJoinFlip D E) (bridgeJoinFace D E)
      (bridgeJoinCrossed D E) (.inr (.inr ()))) := by
  let A := bridgeRetained n
  let eC := componentPair T.1.val A (edgeFlip n (root n)) (root n) hs hc
  let e := (sumCongr cD.e cE.e).trans eC
  have hL : e (.inl (.inr ())) = edgeFlip n (root n) := by
    change (cD.e (.inr ())).val = _
    rw [cD.root]
  have hR : e (.inr (.inr ())) = root n := by
    change (cE.e (.inr ())).val = _
    rw [cE.root]
  have hv : Function.Semiconj e (bridgeJoinRotation D E) T.1.val := by
    rintro (x | x)
    · change (cD.e (capRotation D x)).val = T.1.val (cD.e x).val
      exact congrArg (fun z : PointedComponent T.1.val A (edgeFlip n (root n)) => z.val)
        (cD.rotation x)
    · change (cE.e (capRotation E x)).val = T.1.val (cE.e x).val
      exact congrArg (fun z : PointedComponent T.1.val A (root n) => z.val) (cE.rotation x)
  have hpf : Function.Semiconj e (sumCongr (capFlip D) (capFlip E)) (partialFlip A) := by
    rintro (x | x)
    · change (cD.e (capFlip D x)).val = partialFlip A (cD.e x).val
      exact congrArg (fun z : PointedComponent T.1.val A (edgeFlip n (root n)) => z.val) (cD.flip x)
    · change (cE.e (capFlip E x)).val = partialFlip A (cE.e x).val
      exact congrArg (fun z : PointedComponent T.1.val A (root n) => z.val) (cE.flip x)
  have hf : Function.Semiconj e (bridgeJoinFlip D E) (edgeFlip n) := by
    intro x
    letI : DecidableEq (BridgeDart D E) := Classical.decEq _
    letI : DecidableEq (Dart n) := Classical.decEq _
    change e (sumCongr (capFlip D) (capFlip E) (swap _ _ x)) = edgeFlip n (e x)
    rw [hpf, e.injective.map_swap, hL, hR]
    exact (flip_bridge_partial (e x)).symm
  have hx : ∀ x, bridgeJoinCrossed D E x ↔ (e x).1 ∈ T.2 := by
    rintro (x | x)
    · exact (bridgeJoinCrossed_left D E x).trans (cD.crossed x)
    · exact (bridgeJoinCrossed_right D E x).trans (cE.crossed x)
  exact ⟨encOfRotation T (bridgeJoinRotation D E) (bridgeJoinFlip D E)
    (bridgeJoinCrossed D E) (.inr (.inr ())) e hv hf hx hR⟩

theorem bridge_reconstruction (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n)) :
    ∃ q r : ℕ, ∃ D : Disk q, ∃ E : Disk r,
      p = q + r + 2 ∧ Nonempty (P72.Enc T (bridgeJoinFlip D E) (bridgeJoinFace D E)
        (bridgeJoinCrossed D E) (.inr (.inr ()))) := by
  have hs : ¬ (clusterGraph T.1.val (bridgeRetained n)).Reachable (root n) (edgeFlip n (root n)) :=
    (bridge_iff_same_face T.1 (root n).1).mpr hn.symm
  have hs' : ¬ (clusterGraph T.1.val (bridgeRetained n)).Reachable
      (edgeFlip n (root n)) (root n) := fun hr => hs hr.symm
  have hk : k T.1.val (bridgeRetained n) = 2 := by
    rw [bridgeRetained, deleted_edge_components]
    exact if_pos hn.symm
  have hc := two_components_dichotomy T.1.val (bridgeRetained n) hk
    (edgeFlip n (root n)) (root n) hs'
  obtain ⟨q, D, ⟨cD⟩⟩ := bridge_component_encoding h hn (edgeFlip n (root n)) rfl
    (by simpa only [edgeFlip_involutive'] using hs') hn
  obtain ⟨r, E, ⟨cE⟩⟩ := bridge_component_encoding h hn (root n) rfl hs rfl
  obtain ⟨e⟩ := bridge_enc_of_components D E hs' hc cD cE
  refine ⟨q, r, D, E, ?_, ⟨e⟩⟩
  have hA := isDisk_abstract e h
  exact hA.2.1.symm.trans (bridgeJoin_abstract D E).2.1

#print axioms bridge_reconstruction
end CriticalFK.P73
