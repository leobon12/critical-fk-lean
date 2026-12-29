import CriticalFK.P220DepthBounds
import CriticalFK.P220Literature
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-! Uniform finite shield-entry differences. A connected finite closed cover
suffices; the arcs need not be listed in traversal order. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem contact_distance_le_one (S : S10.WallSystem) (i j : ℕ) (z : Sph)
    (hi : z ∈ wallTrace S i) (hj : z ∈ wallTrace S j) :
    localWallDistance S univ (i, z) (j, z) ≤ 1 := by
  let c := Curve.ofRaw (ContinuousMap.const _ z)
  have hc : c.trace = {z} := by simp [c, Lib.N4_7Dim.trace_ofRaw]
  have hs : c.start = z := Lib.N4_3Rep.start_ofRaw _
  have hf : c.finish = z := Lib.N4_3Rep.finish_ofRaw _
  let a : WallArc := ⟨i, c⟩
  let b : WallArc := ⟨j, c⟩
  have ha : a.In S univ := ⟨by simpa [a, hc] using hi, subset_univ _⟩
  have hb : b.In S univ := ⟨by simpa [b, hc] using hj, subset_univ _⟩
  have hr : IsLocalRoute S univ (i, z) (j, z) [a, b] :=
    Or.inr ⟨a, b, rfl, rfl, rfl, rfl, hs, hf,
      by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
         rcases he with rfl | rfl <;> assumption,
      ⟨hf.trans hs.symm, trivial⟩⟩
  apply (iInf_le _ ⟨[a, b], hr⟩).trans
  by_cases hij : i = j <;> simp [routeCost, a, b, hij]

theorem graphDepth_contact_le {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root i j : ℕ)
    (h : (wallTrace S i ∩ wallTrace S j).Nonempty) :
    d S root j ≤ d S root i + 1 := by
  obtain ⟨z, hi, hj⟩ := h
  exact (graphDepth_le_distance hd S root (i, z) (j, z) hi hj).trans
    (add_le_add le_rfl (contact_distance_le_one S i j z hi hj))

theorem graphDepth_contact_toNat_le {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root i j : ℕ)
    (h : (wallTrace S i ∩ wallTrace S j).Nonempty) :
    (d S root j).toNat ≤ (d S root i).toNat + 1 := by
  have hij := graphDepth_contact_le hd S root i j h
  have hji := graphDepth_contact_le hd S root j i
    (h.imp fun _ hz => ⟨hz.2, hz.1⟩)
  by_cases hi : d S root i = ⊤
  · have hj : d S root j = ⊤ := by
      by_contra hj
      have hf : d S root j + 1 < ⊤ := by simp [lt_top_iff_ne_top, hj]
      have := hji.trans_lt hf
      simp [hi] at this
    simp [hi, hj]
  · have hf : d S root i + 1 ≠ ⊤ := by simp [hi]
    have hn := ENat.toNat_le_toNat hij hf
    rw [ENat.toNat_add hi (show (1 : ℕ∞) ≠ ⊤ by simp)] at hn
    simpa using hn

theorem walk_depth_bound {ι : Type*} {G : SimpleGraph ι} (a : ι → ℕ)
    (ha : ∀ i j, G.Adj i j → a j ≤ a i + 1) {i j : ι} (p : G.Walk i j) :
    a j ≤ a i + p.length := by
  induction p with
  | nil => simp
  | @cons i j k h p ih =>
    have := ha i j h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem curveTrace_closed (a : DirectedPortion) : IsClosed a.trace :=
  (isCompact_Icc.image (Lib.N17_2Window.continuous_run a)).isClosed

theorem curveTrace_preconnected (a : DirectedPortion) : IsPreconnected a.trace :=
  isPreconnected_Icc.image _ (Lib.N17_2Window.continuous_run a).continuousOn

theorem shieldDifferences_bounded {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hH : ShieldGeometry J H) (s : ℕ) (i j : Fin (H.size + 1)) :
    (d (comparisonWalls (J s)) (roots s) (H.vertex s j)).toNat ≤
      (d (comparisonWalls (J s)) (roots s) (H.vertex s i)).toNat + H.size := by
  obtain ⟨γ, _, hγ, _⟩ := hH.2
  have hc : IsPreconnected (⋃ k, (H.arcs k).trace) := hγ ▸ curveTrace_preconnected γ
  obtain ⟨p, hp⟩ := FiniteClosedCoverChains_of (Fin (H.size + 1))
    (fun k => (H.arcs k).trace) (fun k => curveTrace_closed _)
    (fun k => ⟨(H.arcs k).start, curve_start_mem _⟩) hc i j
  have he := walk_depth_bound (G := closedCoverGraph (fun k => (H.arcs k).trace))
    (fun k => (d (comparisonWalls (J s)) (roots s) (H.vertex s k)).toNat)
    (fun k l hkl => graphDepth_contact_toNat_le hd _ _ _ _
      (hkl.2.imp fun z hz => ⟨((hH.1 s).2 k).1.1 hz.1, ((hH.1 s).2 l).1.1 hz.2⟩)) p
  have hn : p.length ≤ H.size := by simpa using hp
  exact he.trans (Nat.add_le_add_left hn _)

/-- The first half of `RelativeArrays` follows deterministically from the
actual common arcs and their connected trace. Infinity is handled explicitly:
all vertices of a connected shield are unreachable together. -/
theorem finite_shieldDifferences {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (H : SharedShield)
    (hH : ShieldGeometry J H) : (range (shieldDifferences d J roots H)).Finite := by
  apply (finite_Icc (fun _ : Fin (H.size + 1) => -(H.size : ℤ))
    (fun _ => (H.size : ℤ))).subset
  rintro _ ⟨s, rfl⟩
  constructor <;> intro i
  · have hu := shieldDifferences_bounded hd J roots H hH s i 0
    dsimp [shieldDifferences]
    omega
  · have hu := shieldDifferences_bounded hd J roots H hH s 0 i
    dsimp [shieldDifferences]
    omega

end CriticalFK.P220
