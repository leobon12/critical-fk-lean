import CriticalFK.P1055Comp
import CriticalFK.P613SeamLabels
import CriticalFK.P613LoopGlue
import CriticalFK.P625Collar

/-! P1055, part 8: two half-planes with a loop whose outsides are equal agree outside the loop (`DMatch`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P612 P613
open S41 (closedH len bank)

variable {K K' : Set ℂ} {w w' z z' q : ℂ} {L L' : Loop} {a b : ℂ → ℂ} {s : ℝ} {x y : Decor}

theorem charted_rooted {h : HField} (H0 : P468.CriticalBoundaryFull2 h) (hw : w ∈ H) : Charted (chg 2 pWin (rootH w) h) := by
  have hf : chg 2 pWin (rootH w) h = chg 2 pWin S04.uncayley (P88.moved 2 (P607.fromPoint (S04.cayley w) (P88.cayley_lt hw)) h) := by
    rw [← P601.centered_half h, P607.fromPoint_zero, P607.fromPoint_root, P607.centered_half 2 h hw]
  rw [hf]
  exact P625.charted_diskP (P468.critical_boundary_full_moved H0 _)

/-- The labels are carried by the composition of the ring charts. -/
theorem T_labels (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) (Q : Rooted x.1 w s) (Q' : Rooted y.1 w' s)
    (he : rimFields a q (discView w x).1 = rimFields b q (discView w' y).1) (t : ℝ) :
    annularChange ‖q‖ a b (S04.boundaryLabel (cl x.1 w) 1 t) = S04.boundaryLabel (cl y.1 w') 1 t := by
  have hp : ∀ {h : HField} {w : ℂ}, Rooted h w s → perim 2 (chg 2 pWin (rootH w) h) = ENNReal.ofReal s := fun Q => Q.circle.2.1
  have hr : ∀ {h : HField} {w : ℂ}, Rooted h w s → S04.CircleLength (circleLen 2 (chg 2 pWin (rootH w) h)) (perim 2 (chg 2 pWin (rootH w) h)).toReal := fun Q => by
    rw [hp Q, ENNReal.toReal_ofReal Q.pos.le]; exact Q.circle
  exact ring_labels A.simple A.sub A.full B.full A.inj B.inj A.root B.root he (charted_rooted Q.full Q.mark) (charted_rooted Q'.full Q'.mark)
    (show 0 < perim 2 (chg 2 pWin (rootH w) x.1) by rw [hp Q]; exact ENNReal.ofReal_pos.2 Q.pos)
    (show perim 2 (chg 2 pWin (rootH w) x.1) < ⊤ by rw [hp Q]; exact ENNReal.ofReal_lt_top) (hr Q) (hr Q') t

theorem local_real (hw : w ∈ H) (hw' : w' ∈ H) {T : ℂ → ℂ} {r r' : ℝ} (h : T (uu w r) = uu w' r') : localCoord (S w w' hw hw' T) (r : ℂ) = r' := by
  show value (rootChart w' hw' (atInfinity T (diskChart w hw (pt (r : ℂ))))) = _
  rw [uu_pt hw]
  show value (rootChart w' hw' (pt (T (uu w r)))) = _
  rw [h, ← uu_pt hw']
  exact congrArg value ((diskChart w' hw').symm_apply_apply (pt (r' : ℂ)))

/-- **The surfaces agree outside.** -/
theorem outside_match (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) (Q : Rooted x.1 w s) (Q' : Rooted y.1 w' s)
    (hl : ∀ t, len 2 t x.1 = len 2 t y.1) (he : rimFields a q (discView w x).1 = rimFields b q (discView w' y).1) :
    S41.OutsideMatch x.1 y.1 K K' (localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b))) := by
  have hT := T_labels A B Q Q' he
  have hpole := S_pole A.mem B.mem (end_map Q Q' hT hl)
  have hT' := T_labels B A Q' Q he.symm
  have hpole' := S_pole B.mem A.mem (end_map Q' Q hT' fun t => (hl t).symm)
  have hb := S_bij A B
  have hb' := S_bij B A
  have hop : IsOpen (H \ K) := (isOpen_lt continuous_const Complex.continuous_im).sdiff A.compact.isClosed
  have hU : points (win (H \ K)) = H \ K := hop.interior_eq
  have hsubH : H \ K ⊆ closedH \ K := fun u hu => ⟨(show 0 < u.im from hu.1).le, hu.2⟩
  have hmaps : MapsTo (localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b))) (H \ K) H := fun u hu => by
    obtain ⟨-, h2, h3⟩ := S_open A B hu
    rw [h3]
    have := h2.1; rw [P615.points_ringWin] at this
    exact rootH_mem B.mem this.2
  have hdiff : DifferentiableOn ℂ (localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b))) (H \ K) := by
    have d1 := (P1007.conf_diskCoord A.mem).diff
    have d2 := annularChange_hol A.full.hol B.full.hol A.inj
    rw [A.full.image] at d2
    have d3 := (P603.conf_rootH B.mem).diff
    refine DifferentiableOn.congr (f := fun u => rootH w' (annularChange ‖q‖ a b (P1007.diskCoord w u))) ?_ fun u hu => (S_open A B hu).2.2
    have hH : points hWin = H := Lib.N4_1.points_hWin
    rw [hH] at d1
    exact d3.comp (d2.comp (d1.mono fun u hu => hu.1) fun u hu => (S_open A B hu).1) fun u hu => (S_open A B hu).2.1.1
  refine ⟨⟨A.compact.isClosed, B.compact.isClosed⟩, local_bij hb hpole, local_continuous hb hpole (S_cont A B),
    ⟨localCoord (S w' w B.mem A.mem (annularChange ‖q‖ b a)), local_continuous hb' hpole' (S_cont B A), fun u hu => ?_⟩, ⟨hdiff, hmaps⟩, ?_, hl, fun t r hr hrK => ?_⟩
  · have h1 := pt_local_of_bij hb hpole hu
    have h2 := pt_local_of_bij hb' hpole' ((local_bij hb hpole).mapsTo hu)
    apply OnePoint.coe_injective
    change pt _ = pt u
    rw [h2, h1]
    exact S_back A B ((P439.pt_closed.2 hu.1 |> fun h => ⟨h, by rw [pt_mem_image]; exact hu.2⟩))
  · have ca : Conf a (ringWin ‖q‖) pWin := P626.ringChart_conf_collar A.full.toRingChart inter_subset_left le_rfl
    have cb : Conf b (ringWin ‖q‖) pWin := P626.ringChart_conf_collar B.full.toRingChart inter_subset_left le_rfl
    have h1 := rimFields_determine ca cb he
    have h2 : chg 2 (ringWin ‖q‖) (rootH w ∘ a) x.1 = chg 2 (ringWin ‖q‖) (rootH w' ∘ b) y.1 := by
      rw [← chg_comp 2 (P603.conf_rootH A.mem) ca, ← chg_comp 2 (P603.conf_rootH B.mem) cb]; exact h1
    have hin : ∀ u ∈ ring ‖q‖, a u ∈ outside pWin L := fun u hu => A.full.image ▸ mem_image_of_mem a hu
    have hback : ∀ u ∈ ring ‖q‖, P1007.diskCoord w (rootH w (a u)) = a u := fun u hu => by
      have := (hin u hu).1; rw [P615.points_ringWin] at this
      exact P1007.diskCoord_rootH A.mem (P1007.mem_disk.2 this.2)
    have him : (rootH w ∘ a) '' ring ‖q‖ = H \ K := by
      rw [image_comp, A.full.image]
      apply Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        exact rootH_outside_mem A.compact A.up A.mark A.simple A.sub A.around A.edge hu
      · exact fun u hu => ⟨_, (S_open A B hu).1, P1007.rootH_diskCoord A.mem hu.1⟩
    refine (field_transport ((P603.conf_rootH A.mem).comp ca) ((P603.conf_rootH B.mem).comp cb) ?_ ?_ ?_ ?_ h2).symm
    · refine ⟨hU.symm ▸ hdiff, hU.symm ▸ (local_bij hb hpole).injOn.mono hsubH, fun u hu => ?_⟩
      rw [hU] at hu
      exact hmaps hu
    · intro u hu
      have : u ∈ H \ K := hU ▸ hu
      exact this.1
    · rw [P615.points_ringWin, hU, him]
    · intro u hu
      rw [P615.points_ringWin] at hu
      have hm : rootH w (a u) ∈ H \ K := him ▸ mem_image_of_mem _ hu
      show localCoord _ (rootH w (a u)) = rootH w' (b u)
      rw [(S_open A B hm).2.2, hback u hu, annularChange_apply A.inj ⟨hu.1.le, hu.2.le⟩]
  · obtain ⟨r', h1, h2, h3⟩ := real_map Q Q' hT hl t hr
    exact ⟨r', h1, local_real A.mem B.mem h2, h3⟩

end CriticalFK.P1055
#print axioms CriticalFK.P1055.outside_match
