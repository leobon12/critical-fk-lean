import CriticalFK.P2286Close
import CriticalFK.P2287
import CriticalFK.P2030Plan
import CriticalFK.P2110Close
import CriticalFK.P2111
import CriticalFK.P2113Close
import CriticalFK.P2114Final

/-! P2286: **the two codes at a common cut have the same transports** (`P2030.Gap3` = `SameTransports`). Both are the transports of e: `links_transports` for the pair (x,x) and for the pair (x,y), whose trees are tied by `TiedLink`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2286
open S15 I01 P701 P557 P598 P1899 P2030
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P1622 (Couples)

/-- A surface is tied to itself. -/
theorem tied_self {v : FieldInput} {U W : Window} {S : Finset ℂ} {ρ : ℝ} {m : ℕ} (h : P1995.RootedLink 1 0 1 U W S ρ m v v) : Tied 1 0 1 m v.1 v.1 := by
  obtain ⟨D,-,R,-,N1,-,-⟩ := h.start
  obtain ⟨V,TV⟩ := P2067.toured R N1
  refine ⟨⟨fun d _ => ?_,fun d _ j p p' h1 h2 => ?_⟩,D,D,V,V,TV,TV,⟨fun d _ => ?_,fun d _ j => ?_,fun d _ _ s _ => ?_⟩⟩
  · simp only [P887.convertNode_one]
  · cases h1.symm.trans h2
    exact ⟨rfl,rfl,rfl,fun k => (div_one _).symm,rfl⟩
  · rw [affine_id, image_id]
  · rw [affine_id, image_id]
  · rw [affine_id]; rfl

/-- The prototype and the shell are tied. -/
theorem tied_link {c : GridCode} {i m : ℕ} {S : Finset ℂ} {ρ : ℝ} {v v' : FieldInput} (h : TiedLink c i S ρ m v v') : Tied (ratio i) (shellShift c) (size c) m v.1 v'.1 := by
  obtain ⟨D,D',V,V',T,T',-,R⟩ := h.rings
  have F := h.link.first
  exact ⟨⟨fun d hd => (F d hd).2.1,fun d hd j => ((F d hd).2.2 j).2⟩,D,D',V,V',T,T',⟨fun d hd => (F d hd).1,fun d hd j => ((F d hd).2.2 j).1,R⟩⟩

/-- **`P2030.Gap3`** from the scaling of marked places and named steps. -/
theorem Gap3_from (ev : EvenLimits1) (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (H : P1860.CutInputs) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (n1 : CriticalFK.P2069.Gap1) (n2 : CriticalFK.P2069.Gap2) (n4 : CriticalFK.P2069.Gap4) (n5 : CriticalFK.P2069.Gap5) : CriticalFK.P2030.Gap3 := by
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg S ρ hS m Γ hΓ hR
  have ey : K13.HasExploration (I01.inputLaw y) := by
    obtain ⟨q,hq⟩ := ex
    exact ⟨q,by rw [show I01.inputLaw y = I01.inputLaw x from s]; exact hq⟩
  have fin := hΓ.finite
  have main := links_transports ev hi hT hF hC h9 n1 n2 n4 n5
  -- the two pairs, as in `P2030.tied_from`
  have hscale := P1836.scale_atTop hx.1
  have rx : Tendsto (fun j => x.primary.scale j / x.primary.scale j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hscale.eventually_gt_atTop 0).mono fun j hj => (div_self hj.ne').symm)
  have ry : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 (ratio i)) :=
    tendsto_const_nhds.congr' ((hscale.eventually_gt_atTop 0).mono fun j hj => by dsimp only; rw [hs j]; unfold ratio; field_simp)
  have vx : ∃ V : P1621.ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads x L := hv.imp fun V h => ⟨h.1,h.2.1,h.2.1⟩
  have good1 : ∀ p ∈ G, Good .marks x ((fun w : ℂ => 0 + 1 * w) '' shellBandOf c) (points (P1998.seen 0 1 (shellInner c))) e p := by
    rw [image_id_one, P1998.seen_one]; exact hg
  have good2 : ∀ p ∈ G, Good .marks x ((fun w : ℂ => shellShift c + size c * w) '' protoBand) (points (P1998.seen (shellShift c) (size c) innerWindow)) e p := by
    rw [P2030.seen_inner]; exact hg
  have inU : Inside (shellInner c) ⊤ := ⟨shell_compact c,fun _ _ => trivial⟩
  let Γ₁ : Measure ((Ω × S10.WallSample) × (Ω × S10.WallSample)) := Γ.map fun r => (r.1,r.1)
  have mΓ : Measurable fun r : (Ω × S10.WallSample) × (Ω' × S10.WallSample) => (r.1,r.1) := measurable_fst.prodMk measurable_fst
  have hΓ₁ : Couples (surfaceLaw .marks x) (surfaceLaw .marks x) Γ₁ := by
    refine ⟨Measure.isFiniteMeasure_map _ _,?_,?_⟩
    · rw [Measure.map_map measurable_fst mΓ]; exact hΓ.left
    · rw [Measure.map_map measurable_snd mΓ]; exact hΓ.left
  have hl₁ : ∀ᵐ r ∂Γ₁, P1995.RootedLink 1 0 1 ⊤ (shellInner c) ∅ 1 m (fieldInput x r.1) (fieldInput x r.2) ∧ Tied 1 0 1 m (surfaceInput x r.1.1) (surfaceInput x r.2.1) := by
    have := P1622.walls_standard
    have hd : MeasurableEmbedding fun s : Ω × S10.WallSample => (s,s) := P204.measurableEmbedding_graph fun ⦃t⦄ a => a
    have h0 : Γ₁ = (Γ.map Prod.fst).map fun s => (s,s) := (Measure.map_map hd.measurable measurable_fst).symm
    rw [h0, hd.ae_map_iff]
    filter_upwards [hΓ.left.ae_le (self_ae hi hT hF H hx.1 ex ⊤ (shellInner c) m)] with r h using ⟨h,tied_self h⟩
  have hl₂ : ∀ᵐ r ∂Γ, P1995.RootedLink (ratio i) (shellShift c) (size c) (disk 4) innerWindow S ρ m (fieldInput x r.1) (fieldInput y r.2) := hR.mono fun _ h => h.rooted
  have ht : 0 < ratio i := by positivity
  obtain ⟨N₁,m1,z1,o1⟩ := main .free .free Ω Ω x x T T F F L L 1 hx hx ex ex vx one_pos rx 0 1 ∅ one_ne_zero ⊤ (shellInner c) inU _ (band_compact c) (band_sub c) e G hG good1 1 one_pos (by simp) m Γ₁ hΓ₁
    (hl₁.mono fun _ h => h.1) (hl₁.mono fun _ h => h.2)
  obtain ⟨N₂,m2,z2,o2⟩ := main .free .free Ω Ω' x y T T' F F' L N (ratio i) hx hy ex ey hv ht ry (shellShift c) (size c) S (size_ne c) (disk 4) innerWindow inner_inside _ protoBand_compact band_inner e G hG good2 ρ hS.1 hS.2 m Γ hΓ
    hl₂ (hR.mono fun _ h => tied_link h)
  refine ⟨N₁,N₂,⟨m1,z1⟩,⟨m2,z2⟩,?_⟩
  unfold P1995.AtExact at o1 o2
  replace o1 := ae_of_ae_map mΓ.aemeasurable o1
  dsimp only at o1
  filter_upwards [o1,o2] with r o1 o2
  filter_upwards [o1,o2] with u o1 o2 hGu hb h' l w l' w' B hN hN' c₁ c₂ S1 S2
  exact (o1 hGu hb h' l w B.one hN c₁ S1).trans (o2 hGu hb h' l' w' B.two hN' c₂ S2).symm

/-- **`P2030.Gap3`**, from named steps. -/
theorem Gap3_of (s1 : CriticalFK.I01.FieldInputMeasurable) (s4 : CriticalFK.S48.TreeExists) (s5 : CriticalFK.S48.FanTheorem) (s6 : CriticalFK.S02.T1_1) (s7 : CriticalFK.S02.CLE4SphereLaw)
    (s8 : CriticalFK.S08.P5_9) (s9 : CriticalFK.S07.P5_3) (s10 : CriticalFK.S07.P5_3_complete) (s11 : CriticalFK.S07.P5_7_repaired) (s12 : CriticalFK.S10.P6_1) (s13 : CriticalFK.S10.U6_1a_signs)
    (s14 : CriticalFK.S43.U6_1a_signs) (s15 : CriticalFK.S44.P5_3) (s16 : CriticalFK.S44.P5_3_mixed) (s17 : CriticalFK.S44.Q13_dense) (s18 : CriticalFK.S44.Q17_clock) : CriticalFK.P2030.Gap3 :=
  Gap3_from P2287.EvenLimits1_of s1 s4 s5 ⟨s9,s15,s11,s16,s17,s18⟩ s6 s8 (P2110.Gap1_of s1 s4 s5 s6 s8) (P2111.Gap2_of s1 s4 s5 s6 s8) (P2113.Gap4_closed s1 s7 s6 s10 s11 s8 s12 s13 s15 s16 s17 s18 s5 s4)
    (P2114.Gap5_of s1 s4 s5 s6 s8 s7 s12 s14 s9 s15 s11 s16 s17 s18)

end CriticalFK.P2286
#print axioms CriticalFK.P2286.Gap3_of
#print axioms CriticalFK.P2286.Gap3_from
