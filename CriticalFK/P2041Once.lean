import CriticalFK.P2041Class
import CriticalFK.P1905Circle

/-! P2041: **`P2058.Once` for one exploration** (`once_of`), with no probability: two routes of one caller which meet after their separation x₀ would have a common point y in the open region after x₀; by
`P227.SFan.Ok.gap` both targets lie in one gap (l,r) of the rim which contains no point of the route before y; but x₀ is on the rim strictly between the two targets (`at_cut`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open S04 (lengthTurn CircleLength turn)
open P1905 (hgt)
open P1552 P1553
open K13 (arc)

theorem turn_lt {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x z z' : ℂ} (h : lengthTurn ν x z < lengthTurn ν x z') : turn x z < turn x z' := by
  by_contra hn
  refine absurd h (not_lt.2 ?_)
  have := P91.CircleLength.finite H
  rw [P91.coord_eq hs H, P91.coord_eq hs H]
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) hs.le
  rintro w ⟨h1,h2⟩; exact ⟨h1,h2.trans_le (not_lt.1 hn)⟩

/-- A point of smaller positive height on one side of y is strictly between y and the other point, counted from x. -/
theorem between_turn {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x y ξ z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ = 1) (σ : S07.Side)
    (h1 : 0 < hgt ν y σ ξ) (h2 : hgt ν y σ ξ < hgt ν y σ z) (h3 : hgt ν y σ z < hgt ν y σ x) :
    (turn x y < turn x ξ ∧ turn x ξ < turn x z) ∨ (turn x z < turn x ξ ∧ turn x ξ < turn x y) := by
  have c := fun (b d : ℂ) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) => P468.coord_change hs H (a := x) hx hb hd
  have hm := fun (b : ℂ) => P468.coord_mem hs H (a := x) hx b
  have h0 := P1860.turn_self hs H hx
  have my := hm y; have mξ := hm ξ; have mz := hm z
  have fr : ∀ {a b : ℝ}, a ∈ Ico (0:ℝ) 1 → b ∈ Ico (0:ℝ) 1 → Int.fract (a - b) = if b ≤ a then a - b else a - b + 1 := fun {a b} ha hb => by
    split_ifs with h
    · exact Int.fract_eq_self.2 ⟨by linarith,by linarith [ha.2,hb.1]⟩
    · rw [← Int.fract_add_one]; exact Int.fract_eq_self.2 ⟨by linarith [ha.1,hb.2],by linarith [not_le.1 h]⟩
  have m0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,one_pos⟩
  cases σ
  · right
    simp only [hgt, P1860.arc_turn hs H] at h1 h2 h3
    rw [mul_lt_mul_iff_right₀ hs] at h2 h3
    replace h1 := pos_of_mul_pos_right h1 hs.le
    rw [c ξ y hξ hy] at h1 h2
    rw [c z y hz hy] at h2 h3
    rw [fr my mξ] at h1 h2
    rw [fr my mz] at h2 h3
    refine ⟨turn_lt hs H ?_,turn_lt hs H ?_⟩ <;> split_ifs at h1 h2 h3 <;> linarith [my.1,my.2,mξ.1,mξ.2,mz.1,mz.2]
  · left
    simp only [hgt, P1860.arc_turn hs H] at h1 h2 h3
    rw [mul_lt_mul_iff_right₀ hs] at h2 h3
    replace h1 := pos_of_mul_pos_right h1 hs.le
    rw [c y ξ hy hξ] at h1 h2
    rw [c y z hy hz] at h2 h3
    rw [c y x hy hx, h0, fr m0 my] at h3
    rw [fr mξ my] at h1 h2
    rw [fr mz my] at h2 h3
    refine ⟨turn_lt hs H ?_,turn_lt hs H ?_⟩ <;> split_ifs at h1 h2 h3 <;> linarith [my.1,my.2,mξ.1,mξ.2,mz.1,mz.2]

open P1862 (marks filling br Stay between)
open S07 (branchPath sidePath sideJump IsJump)
open P2072 (Room)
open P227 (Slot slotFan slot_ok slot_test slot_path slot_region slot_back)

/-- **Two routes of one caller through one point.** -/
theorem once_of {w : Full} {V : Visits} (H : Good w V) (R : Room (tr w)) (g1 : ∀ n, K13.Met w.2.1 n → P1991.Good1 (tr w) n) (con : P1991.Contacts w V)
    (slots : ∀ n, K13.Met w.2.1 n → Slot K13.depth (K13.alone w.2.1) 0 n) : P2058.Once w V := by
  intro n hn j k s s' hs hs' e
  have hM : K13.Met w.2.1 n := by obtain ⟨a,rfl⟩ := id hn; exact P1991.tour_met H.tour.1 a
  have G1 := g1 n hM
  obtain ⟨f,S⟩ := exists_sep G1
  change Sep w.2 n f at S
  by_cases hjk : j = k
  · subst hjk
    exact ⟨H.level.inj n hn j hs hs' e,fun q _ => agree_refl _ _ _ _⟩
  -- up to the separation the routes are one
  have low : ∀ {i l : ℕ} {x : ℝ≥0}, i ≠ l → x ≤ f i l → track w.2 n l x = track w.2 n i x ∧ (x : ℝ≥0∞) < life w.2 n l := fun {i l x} hil hx => by
    refine ⟨?_,lt_of_le_of_lt (by rw [S.comm] at hx; exact_mod_cast hx) (S.life l i hil.symm)⟩
    rcases hx.lt_or_eq with h | rfl
    · exact (((S.agree l i x).2 (S.symm (.inr h))) x le_rfl).1
    · obtain ⟨σ,hd,hp⟩ := S.meet i l hil
      exact (con.keep n hn i σ _ hd l hp).2
  have ag : ∀ {x : ℝ≥0}, x ≤ f j k → ∀ q < x, Agree w.2 n j k q := fun hx q hq => (S.agree _ _ _).2 (.inr (hq.trans_le hx))
  by_cases h1 : s ≤ f j k
  · obtain ⟨a,b⟩ := low hjk h1
    exact ⟨H.level.inj n hn k b hs' (a.trans e),ag h1⟩
  by_cases h2 : s' ≤ f j k
  · obtain ⟨a,b⟩ := low (Ne.symm hjk) (S.comm j k ▸ h2)
    have : s = s' := H.level.inj n hn j hs b (e.trans a.symm)
    exact ⟨this,ag (this ▸ h2)⟩
  exfalso
  push Not at h1 h2
  set T := f j k with hT
  have hTl : (T : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast h1) hs
  -- the fan
  have hS := slots n hM
  have ok := slot_ok hS.all.ok
  set F := slotFan ∅ K13.depth (K13.alone w.2.1) 0 n with hF
  have yj : aim w.2 n j ∈ F.Y := slot_test hS.all.ok j
  have yk : aim w.2 n k ∈ F.Y := slot_test hS.all.ok k
  have pj : F.P (aim w.2 n j) = S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (aim w.2 n j) := slot_path hS.all.ok yj
  have pk : F.P (aim w.2 n k) = S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (aim w.2 n k) := slot_path hS.all.ok yk
  obtain ⟨a,b,a0,ab,b1,ea,eb,-⟩ := (H.level.line n hn j _ _).1 ⟨T,s,h1.le,hs,rfl,rfl⟩
  obtain ⟨b',b₂,b0',bb,b1',eb',-,-⟩ := (H.level.line n hn k _ _).1 ⟨s',s',le_rfl,hs',rfl,rfl⟩
  change (S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (aim w.2 n j)).run a = _ at ea
  change (S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (aim w.2 n j)).run b = _ at eb
  change (S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (aim w.2 n k)).run b' = _ at eb'
  rw [← pj] at ea eb
  rw [← pk] at eb'
  have hab : a < b := lt_of_le_of_ne ab fun h => h1.ne (H.level.inj n hn j hTl hs (by rw [← ea, ← eb, h]))
  obtain ⟨u,hu,huR⟩ := ok.enters _ yj a b a0 hab b1
  have huI : u ∈ unitInterval := ⟨a0.trans hu.1.le,hu.2.le.trans b1⟩
  have hbI : b ∈ unitInterval := ⟨a0.trans ab,b1⟩
  have hbI' : b' ∈ unitInterval := ⟨b0',bb.trans b1'⟩
  have hpre := ok.meet _ yj _ yk b hbI b' hbI' (by rw [eb, eb', e])
  have hut : (F.P (aim w.2 n j)).run u ∈ (F.P (aim w.2 n k)).trace := by
    have h3 := IGBlueprint.Lib.N15_1.trace_part (F.P (aim w.2 n j)) le_rfl hbI.1 hbI.2
    have h4 := IGBlueprint.Lib.N15_1.trace_part (F.P (aim w.2 n k)) le_rfl hbI'.1 hbI'.2
    have h5 : (F.P (aim w.2 n j)).run u ∈ ((F.P (aim w.2 n j)).part 0 b).trace := h3 ▸ mem_image_of_mem _ ⟨huI.1,hu.2.le⟩
    rw [hpre, h4] at h5
    exact image_mono (Icc_subset_Icc_right hbI'.2) h5
  obtain ⟨l,r,-,-,-,g1',g2,-⟩ := ok.gap _ yj u huI huR
  have kj := (g1' _ yj).1 (mem_image_of_mem _ huI)
  have kk := (g1' _ yk).1 hut
  -- x₀ is on the rim, between the targets
  obtain ⟨σ,hd,hp⟩ := S.meet j k hjk
  have D := G1.rim
  obtain ⟨M,hMp,hL⟩ := D.len
  set m := marks (tr w) n with hm
  have hj : IsJump (branchPath (br m (P1862.height (tr w) n) (filling (tr w) n) j)) (T,σ) := ⟨hd.1,hd.2.1,hd.2.2.ne⟩
  have hSt : Stay m (P1862.height (tr w) n) (filling (tr w) n) j (T,σ) k := by cases σ <;> exact hp
  have hcut := at_cut D hj hd.2.2 hSt
  rw [total hMp hL] at hcut
  set ν : Measure ℂ := (m.1.2.2 : Measure ℂ) with hν
  set p := sidePath (branchPath (br m (P1862.height (tr w) n) (filling (tr w) n) j)) σ T with hpp
  set ξ := P1905.lab ν M (m.2.2 j) σ p with hξ
  have hx0 : track w.2 n j T = (K13.quantum w.2.1 n).embed ξ := by
    rw [← hcut]
    exact congrArg (K13.quantum w.2.1 n).embed (S07.completedTrunk_before (br m (P1862.height (tr w) n) (filling (tr w) n) j) T hd.2.1).symm
  obtain ⟨τ,Sp⟩ := D.split
  have be : ∀ i, between m j σ i = hgt ν (m.2.2 j) σ (m.2.2 i) := fun i => by cases σ <;> rfl
  have p0 : 0 < p := (P2005.side_floor (Sp.corner j) σ hd.2.1).trans_le
    (csInf_le ⟨0, by rintro _ ⟨q, -, rfl⟩; exact P1904.side_nonneg (Sp.corner j) σ q⟩ ⟨T, self_mem_Iic, rfl⟩)
  have hkk := P1905.lab_hgt hMp hL (D.circle j) σ (D.circle k) (fun h => hjk (D.inj h).symm)
  have pk1 : p < hgt ν (m.2.2 j) σ (m.2.2 k) := by rw [← be]; exact hSt.1
  have hξh : hgt ν (m.2.2 j) σ ξ = p := P1905.hgt_lab hMp hL (D.circle j) σ ⟨p0,pk1.trans hkk.1.2⟩
  have hsrc : hgt ν (m.2.2 j) σ (m.2.2 k) < hgt ν (m.2.2 j) σ m.2.1 := by
    have h5 : sidePath (branchPath (br m (P1862.height (tr w) n) (filling (tr w) n) j)) σ 0 = hgt ν (m.2.2 j) σ m.2.1 := by
      have h6 := D.zero j
      cases σ
      · exact congrArg Prod.fst h6
      · exact congrArg Prod.snd h6
    rw [← h5, ← be]
    exact hSt.2.trans_le (csInf_le ⟨0, by rintro _ ⟨q, -, rfl⟩; exact P1904.side_nonneg (Sp.corner j) σ q⟩ ⟨0, hd.1, rfl⟩)
  have ξ1 : ‖ξ‖ = 1 := P1905.lab_unit (D.circle j) σ p
  have hbt := between_turn hMp hL (x := m.2.1) D.src.1 (D.circle j) ξ1 (D.circle k) σ (by rw [hξh]; exact p0) (by rw [hξh]; exact pk1) hsrc
  have tt : ∀ z : ℂ, ‖z‖ = 1 → F.T ((K13.quantum w.2.1 n).embed z) = turn m.2.1 z := fun z hz => by
    show S04.turn _ _ = _
    exact congrArg (turn m.2.1) (slot_back hS.all.ok z hz)
  have hxf : (F.P (aim w.2 n j)).run a ∈ frontier F.R := by
    rw [ea, hx0]
    have h7 : F.R = P1862.region (tr w) n := slot_region
    rw [h7, ← rim_frontier R hM G1]
    exact ⟨ξ,ξ1,rfl⟩
  have hno := g2 a ⟨a0,hu.1.le⟩ hxf
  rw [ea, hx0, tt ξ ξ1] at hno
  have tj : F.T (aim w.2 n j) = turn m.2.1 (m.2.2 j) := tt _ (D.circle j)
  have tk : F.T (aim w.2 n k) = turn m.2.1 (m.2.2 k) := tt _ (D.circle k)
  rw [tj] at kj
  rw [tk] at kk
  rcases hbt with ⟨h8,h9⟩ | ⟨h8,h9⟩
  · exact hno ⟨kj.1.trans h8,h9.trans kk.2⟩
  · exact hno ⟨kk.1.trans h8,h9.trans kj.2⟩

end CriticalFK.P2041
#print axioms CriticalFK.P2041.once_of
