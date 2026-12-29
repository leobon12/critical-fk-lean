import CriticalFK.P1055Good
import CriticalFK.P615Plan

/-! P1055: `P615.Gap5`, the odd levels of one round. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P615 P889
open S41 (len lenM)

variable {R : Reader} {𝒞 : Set (Set ℂ)} {p p' : MDuo} {s : Side} {σ : List ℕ}

/-- The two sides of the disk have the lengths which are listed in `dat`. -/
theorem len_eq (G : Good R 𝒞 p) (G' : Good R 𝒞 p') {v v' : S44.Node} (hv : S44.cell s p.1 σ = some v) (hv' : S44.cell s p'.1 σ = some v')
    (hd : dat s σ p.1 = dat s σ p'.1) (t : Side) : len 2 t v.duo.1 = len 2 t v'.duo.1 := by
  have h1 : (S44.cell s p.1 σ).elim 0 (fun v => S41.sideLens 2 v.duo.1) = (S44.cell s p'.1 σ).elim 0 (fun v => S41.sideLens 2 v.duo.1) :=
    congrArg (fun q : Dat => q.2.2) hd
  rw [hv, hv'] at h1
  have h2 : S41.sideLens 2 v.duo.1 = S41.sideLens 2 v'.duo.1 := h1
  have f := (G.fits s σ v hv).1.2
  have f' := (G'.fits s σ v' hv').1.2
  cases t
  · exact (ENNReal.toReal_eq_toReal_iff' (f _).2.ne (f' _).2.ne).1 (congrArg Prod.fst h2)
  · exact (ENNReal.toReal_eq_toReal_iff' (f _).2.ne (f' _).2.ne).1 (congrArg Prod.snd h2)

theorem content_level {v : S44.Node} (hv : S44.cell s p.1 σ = some v) : (content s σ p).1 = Reader.level s σ.length v.duo := by
  simp only [content, hv, Option.elim_some]

/-- The disk with its loops. -/
theorem cell_decor (ho : ¬ Even σ.length) {v : S44.Node} (hv : S44.cell s p.1 σ = some v) :
    ((content s σ p).1.1, R.disk (content s σ p).1) = (v.duo.1, R.cell s σ.length v.duo) := by
  rw [content_level hv, Reader.cell, ite_eq_right ho]; rfl

theorem rooted_cell (G : Good R 𝒞 p) (hAt : p ∈ At s σ) {v : S44.Node} (hv : S44.cell s p.1 σ = some v) :
    Rooted (content s σ p).1.1 (content s σ p).2 (lenM 2 v.duo.1 univ).toReal := by
  have hq := P1008.content_good G.sample.cells hAt
  have he : (content s σ p).1.1 = v.duo.1 := by rw [content_level hv]; rfl
  obtain ⟨f, g⟩ := G.fits s σ v hv
  rw [he]
  exact ⟨g, hq.1, ENNReal.toReal_pos (P626.fit_total f).1.ne' (P626.fit_total f).2.ne, P626.fit_rooted_circle f g hq.1, fine_of_fit f⟩

/-- What is known about the first loop of the disk and of the surface. -/
theorem hole_data (G : Good R 𝒞 p) (ho : ¬ Even σ.length) (hAt : p ∈ At s σ) {v : S44.Node} (hv : S44.cell s p.1 σ = some v)
    {L L₁ : Loop} {z : ℂ} {O O₁ : S49.Rim} {I I₁ : Core}
    (H : Hole 0 (P615.view R (content s σ p)) L z O I) (H₁ : Hole 0 (P615.view R p) L₁ (incl s σ p z) O₁ I₁) :
    ∃ (hw : (content s σ p).2 ∈ IGBlueprint.H) (hp : p.2 ∈ IGBlueprint.H), inNode v (hole (content s σ p).2 hw L) = hole p.2 hp L₁ ∧
      localCoord v.chart (rootH (content s σ p).2 z) = rootH p.2 (incl s σ p z) := by
  have hq := P1008.content_good G.sample.cells hAt
  obtain ⟨e, P⟩ := part_odd G.sample hAt ho
  obtain ⟨j, rfl⟩ := H.1
  obtain ⟨i, rfl⟩ := H₁.1
  have hz := H.norm_lt
  have hi : i = e j := by
    refine same_loop P.big.1 H₁.mem ?_
    rw [flat_trace_image (P.loops j), incl_eq hAt hz]
    exact mem_image_of_mem _ H.mem
  subst hi
  refine ⟨hq.1, G.sample.good.1, hole_node hv G.sample.good.1 hq.1 (P.small.1.1 j) (P.small.2 j) (P.loops j) (P.full j) (P.big.1.1 _) (P.big.2 _), ?_⟩
  obtain ⟨v₁, hv₁, hzv⟩ := hAt
  obtain rfl := Option.some.inj (hv.symm.trans hv₁)
  rw [incl_eq ⟨v, hv, hzv⟩ hz]
  exact (P1007.rootH_cellIncl hv hzv (P1007.mem_disk.2 hz)).symm

/-- **Second half**: the outside is a function of `dat` and of the outside in the disk. -/
theorem second_half (tree : E2_tree) (ring : E2_ring) (hR : Reads R) (h𝒞 : S41.RemClass 𝒞) (G : Good R 𝒞 p) (G' : Good R 𝒞 p')
    (ho : ¬ Even σ.length) (hAt : p ∈ At s σ) (hAt' : p' ∈ At s σ) (hd : dat s σ p.1 = dat s σ p'.1)
    {L L' L₁ L₁' : Loop} {z z' : ℂ} {O O₁ O₁' : S49.Rim} {I I' I₁ I₁' : Core}
    (H : Hole 0 (P615.view R (content s σ p)) L z O I) (H' : Hole 0 (P615.view R (content s σ p')) L' z' O I')
    (H₁ : Hole 0 (P615.view R p) L₁ (incl s σ p z) O₁ I₁) (H₁' : Hole 0 (P615.view R p') L₁' (incl s σ p' z') O₁' I₁') : O₁ = O₁' := by
  obtain ⟨v, hv, -⟩ := id hAt
  obtain ⟨v', hv', -⟩ := id hAt'
  have hσ : σ ≠ [] := cell_mem hAt
  have hq := P1008.content_good G.sample.cells hAt
  have hq' := P1008.content_good G'.sample.cells hAt'
  have hl := len_eq G G' hv hv' hd
  have hoff : offPath s σ p.1 = offPath s σ p'.1 := congrArg (fun q : Dat => q.2.1) hd
  obtain ⟨hw, hp, k1, k2⟩ := hole_data G ho hAt hv H H₁
  obtain ⟨hw', hp', k1', k2'⟩ := hole_data G' ho hAt' hv' H' H₁'
  obtain ⟨a, ha, hai, haq, hf, hloop⟩ := P613.closed_outer H.2.2
  obtain ⟨b, hb, hbi, hbq, hf', hloop'⟩ := P613.closed_outer H'.2.2
  have A := holed_of hw H.2.2.simple H.2.2.sub H.2.2.around ha hai haq
  have B := holed_of hw' H'.2.2.simple H'.2.2.sub H'.2.2.around hb hbi hbq
  have Q := rooted_cell G hAt hv
  have Q' := rooted_cell G' hAt' hv'
  have hs : (lenM 2 v.duo.1 univ).toReal = (lenM 2 v'.duo.1 univ).toReal := by
    rw [P285.lenM_univ, P285.lenM_univ]
    exact congrArg ENNReal.toReal (congrArg₂ (· + ·) (hl .left) (hl .right))
  rw [← hs] at Q'
  have hl' : ∀ t, len 2 t (content s σ p).1.1 = len 2 t (content s σ p').1.1 := fun t => by
    rw [content_level hv, content_level hv']; exact hl t
  have M := dmatch (x := ((content s σ p).1.1, R.disk (content s σ p).1)) (y := ((content s σ p').1.1, R.disk (content s σ p').1))
    A B Q Q' hl' (hf.symm.trans hf') hq.2.1 hq.2.2 hq'.2.1 hq'.2.2 hloop hloop' H.1 H'.1
  rw [cell_decor ho hv, cell_decor ho hv'] at M
  obtain ⟨ψ, N⟩ := tree R hR 𝒞 h𝒞 p.1 p'.1 s σ hσ (G.path s σ v hv) (G'.path s σ v' hv') (fun i => hoff ▸ same_off _) v v' hv hv' _ _ _ _ _
    (Or.inr ⟨A.compact, A.up, B.compact, B.up, P612.rootH_mem hw H.norm_lt⟩) M
  rw [k1, k1', k2, k2'] at N
  obtain ⟨a₁, ha₁, hai₁, haq₁, -⟩ := P613.closed_outer H₁.2.2
  obtain ⟨b₁, hb₁, hbi₁, hbq₁, -⟩ := P613.closed_outer H₁'.2.2
  have A₁ := holed_of hp H₁.2.2.simple H₁.2.2.sub H₁.2.2.around ha₁ hai₁ haq₁
  have B₁ := holed_of hp' H₁'.2.2.simple H₁'.2.2.sub H₁'.2.2.around hb₁ hbi₁ hbq₁
  exact ring (p.1.1, R.disk p.1) (p'.1.1, R.disk p'.1) _ _ _ _ p.2 p'.2 ψ (fine_of_fit G.fit) (fine_of_fit G'.fit)
    G.sample.good.2.1 G'.sample.good.2.1 G.sample.good.2.2 G'.sample.good.2.2 A₁.compact A₁.up B₁.compact B₁.up A₁.mark B₁.mark N
    _ _ _ _ O₁ O₁' I₁ I₁' A₁.edge B₁.edge rfl rfl H₁.2.2 H₁'.2.2

/-- **Odd levels.** -/
theorem Gap5_of : CriticalFK.P615.Gap5 := by
  intro hh _ tree ring _ R 𝒞 hR h𝒞 hP hL
  refine ⟨{p | Good R 𝒞 p}, good_ae hh hR hP hL, fun s σ ho p G hAt => ⟨fun L z O I H => first_half G ho hAt H, ?_⟩⟩
  intro p' G' hAt' hd L L' z z' O I I' L₁ L₁' O₁ O₁' I₁ I₁' H H' H₁ H₁'
  exact second_half tree ring hR h𝒞 G G' ho hAt hAt' hd H H' H₁ H₁'

end CriticalFK.P1055
#print axioms CriticalFK.P1055.Gap5_of
