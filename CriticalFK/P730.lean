import CriticalFK.P730Bank
import CriticalFK.P730Old
import CriticalFK.P730Fresh
import CriticalFK.P114Born
import CriticalFK.P468Plan

/-! P730: the side of a cut of odd level is the side of its bead (`P468.Gap4`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P730
open P25 S44 P468
open S05 (MarkedD Geometry rawCut PinchDisk birthTime bornRegion birthSide rationalPoint)
open P114 (Ma Hu Off tl)
open P106 (drv)

theorem born_half {d : MarkedD} (hd : P112.Marks d) {A : Set ℂ} (hA : A ⊆ H) : Hu d (Ma d '' A) = A := by
  ext z
  constructor
  · rintro ⟨hz, w, hw, he⟩
    exact P114.ma_inj hd (show 0 ≤ w.im from le_of_lt (hA hw)) (show 0 ≤ z.im from le_of_lt hz) he ▸ hw
  · exact fun hz => ⟨hA hz, mem_image_of_mem _ hz⟩

theorem corner {ω : Om} {ψ : HField} {g : Geometry} {s : Side} {σ : List ℕ} {k : ℕ} (S : Site ω ψ g s σ k)
    {d : MarkedD} (hd : P112.Marks d) (hgen : P106.Gen g) {q : ℂ} (O : Off d g q)
    (he : bornRegion d g q = Ma d '' V (ct ω s σ k)) {r u : ℝ≥0} (P : Place ω ψ s σ r) (L : Last g r u) :
    Corner (drv g) (tl g) (birthTime d g q).toNNReal (V (ct ω s σ k)) (localCoord (ct ω s σ k)) u := by
  have hgd := cuttingTree_ok.gd ((s, k) :: beadAddress s σ) ω
  have him : tl g '' Icc 0 (u : ℝ) = g.full '' Icc 0 u := by
    have := P114.tl_img g 0 u; rwa [NNReal.coe_zero] at this
  have hu : tl g u = g.full u := by simp [tl]
  refine ⟨P114.tl_trace hgen, hgen.drv_cont, hgen.drv_zero, ?_, u.coe_nonneg, S.cont, hgd.diff, S.inj, rfl, ?_, ?_, ?_⟩
  · have h := O.cutOff hd hgen
    rwa [he, born_half hd hgd.V_sub] at h
  · rw [hu, L.tip S.tour, S.tip P]
  · intro t ht
    rw [hu]
    exact S.once L (NNReal.coe_lt_coe.1 (by
      rwa [Real.coe_toNNReal t (u.coe_nonneg.trans ht.le)]))
  · intro ε hε
    rw [him]
    exact S.fresh P L hε

/-- The side of an odd cut, for the disk of the tree. -/
theorem old_born_free_side {ω : Om} {ψ : HField} {g : Geometry} {s : Side} {σ : List ℕ} {k : ℕ}
    (S : Site ω ψ g s σ k) {d : MarkedD} (hd : P112.Marks d) (hgen : P106.Gen g) {q : ℂ} (O : Off d g q)
    (he : bornRegion d g q = Ma d '' V (ct ω s σ k))
    (hf : ¬ ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal)) : birthSide d g q = sideNo s := by
  obtain ⟨r, P⟩ := S.place
  obtain ⟨u, L⟩ := exists_last S.tour r
  have C := corner S hd hgen O he P L
  obtain ⟨w, hw, -, hwv⟩ := O.probe hd
  rw [he, born_half hd (cuttingTree_ok.gd _ ω).V_sub] at hw
  have hs := P100.side_free (d := d) (g := g) (q := q) hf
  rw [hwv] at hs
  have him : tl g '' Icc 0 (u : ℝ) = g.full '' Icc 0 u := by
    have := P114.tl_img g 0 u; rwa [NNReal.coe_zero] at this
  have hbank : ∀ x ∈ s.ray, (localCoord (ct ω s σ k) x ∉ H ∨ localCoord (ct ω s σ k) x ∈ tl g '' Icc 0 u) ∧
      localCoord (ct ω s σ k) x ∉ tl g '' Icc u (birthTime d g q).toNNReal := fun x hx => by
    obtain ⟨h1, h2⟩ := S.hold P L hx
    rw [him, P114.tl_img]
    exact ⟨h1, fun ⟨t, ht, e⟩ => h2 t ht.1 e⟩
  have hne : (𝓝[<] (((birthTime d g q).toNNReal : ℝ≥0) : ℝ)).NeBot := inferInstance
  cases s with
  | left =>
    have h := C.left (fun x hx => hbank x (by simpa [Side.ray, Side.sign] using hx)) hw
    simpa [sideNo, Side.select] using hs.2 h
  | right =>
    have h := C.right (fun x hx => hbank x (by simpa [Side.ray, Side.sign] using hx)) hw
    have hn : ¬ birthSide d g q = true := fun h' => by
      obtain ⟨v, h1, h2⟩ := ((hs.1 h').and h).exists
      exact lt_asymm h1 h2
    simpa [sideNo, Side.select] using hn

/-- **P730.** -/
theorem Gap4_of : CriticalFK.P468.Gap4 := by
  intro d x g ω G T N s σ v hv hodd j ch hj he
  obtain ⟨τ, k, hm⟩ := cell_match_forward (N s) T.loops.1 T.lines T.pockets hv
  obtain ⟨a, ha, hh⟩ := hm.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := hh.region ha
  have hoddt : ¬ Even τ.length := hm.length ▸ hodd
  obtain ⟨B, -⟩ := raw_born G.marks G.gen hj
  rw [he, hr] at B
  have S : Site ω x.2 g s τ k := ⟨T.loops, T.geometry, T.pockets, G.tour, G.domains, G.disjoint,
    hm.nonempty, hoddt, hm.occupied⟩
  have hc := (P100.raw_iff.1 hj).1
  have O : Off d g (rationalPoint j) := ⟨hc.2.2.1, hc.2.2.2⟩
  have hreg : bornRegion d g (rationalPoint j) = Ma d '' V (ct ω s τ k) := by
    rw [← rawCut_image G.marks ⟨G.gen.tame, G.gen.full0⟩ hj, he, hr]
  rw [raw_side hj]
  refine old_born_free_side S G.marks G.gen O hreg ?_
  rintro ⟨n, a, hn⟩
  exact hoddt ((old_born_positive_iff G.marks T.loops T.geometry T.pockets T.noTouch G.tour G.domains
    G.disjoint hm.nonempty hm.occupied B).1 ⟨n, a, _, hn, rfl⟩)

end CriticalFK.P730

#print axioms CriticalFK.P730.Gap4_of
