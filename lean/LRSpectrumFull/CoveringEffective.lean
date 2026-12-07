import LRSpectrumFull.CoveringAtInfinity

/-!
# Effective Theorem C, and lower bounds for the number of rounds

Definitions are those of `CoveringAtInfinity` (after Rifford, arXiv:2111.13688v2).

* `theoremC_effective`: if all `(d-1)`-tuples of speeds `≥ 1` are covered in `N` rounds at level
  `l'`, then every `d`-tuple with a speed `≥ Q^d`, `Q = ⌈1/(2(l'-l))⌉`, is covered in `N` rounds at
  level `l` (`0 < l < l' ≤ 1/2`).
* `coveringEffective_of_riffordN`: with `N = N_{d-1}`, level `δ_d`, radius `((d+1)(d+2)/2)^d`.
* `two_le_riffordN`: `N_d ≥ 2` for `4 ≤ d ≤ 12` (explicit points, kernel `decide`).
* `not_oneRound_seven`, `not_oneRound_nine`, `not_oneRound_twelve`: for `d = 7, 9, 12` there are
  tuples with an arbitrarily large speed which are not covered in one round.
* `level_six`: the six-speed point has one-round level exactly `1/9`.
-/

namespace CoveringAtInfinity

/-! ## The effective theorem -/

theorem theoremC_effective (e N : ℕ) {l l' : ℝ} (hl : 0 < l) (hll : l < l') (hl2 : l' ≤ 1 / 2)
    (hyp : ∀ w : Fin e → ℝ, (∀ i, 1 ≤ w i) → Covered N l' w)
    (z : Fin (e + 1) → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hbig : ∃ i, ((⌈1 / (2 * (l' - l))⌉₊ : ℝ)) ^ (e + 1) ≤ z i) :
    Covered N l z := by
  classical
  set ε := l' - l with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set Q : ℕ := ⌈1 / (2 * ε)⌉₊ with hQ
  have hQ0 : 0 < Q := by rw [hQ]; exact Nat.ceil_pos.2 (by positivity)
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ0
  have hQε : 1 / (Q:ℝ) ≤ 2 * ε := by
    have h1 : 1 / (2 * ε) ≤ (Q:ℝ) := by rw [hQ]; exact Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hQr]; linarith
  set P : ℕ := Q ^ (e + 1) with hP
  have hPr : (0:ℝ) < P := by rw [hP]; push_cast; positivity
  set h : ℝ := 2 * ε / P with hh
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhP : h * P = 2 * ε := by rw [hh]; field_simp
  -- pigeonhole
  have hbox : ∀ x : ℝ, ⌊(Q:ℝ) * Int.fract x⌋₊ < Q := by
    intro x
    rw [Nat.floor_lt (mul_nonneg hQr.le (Int.fract_nonneg x))]
    exact mul_lt_of_lt_one_right hQr (Int.fract_lt_one x)
  set cell : Fin (P + 1) → (Fin (e + 1) → Fin Q) :=
    fun i k => ⟨⌊(Q:ℝ) * Int.fract ((i.val : ℝ) * h * z k)⌋₊, hbox _⟩ with hcell
  have hcard : Fintype.card (Fin (e + 1) → Fin Q) < Fintype.card (Fin (P + 1)) := by
    simp [hP]
  have hpair : ∃ i j : Fin (P + 1), i.val < j.val ∧ cell i = cell j := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hlt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hpair
  set σ : ℝ := ((j.val : ℝ) - i.val) * h with hσ
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have hjP : (j.val : ℝ) ≤ P := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have hσh : h ≤ σ := by
    rw [hσ]; exact le_mul_of_one_le_left hh0.le (by linarith)
  have hσ0 : 0 < σ := lt_of_lt_of_le hh0 hσh
  have hσε : σ ≤ 2 * ε := by
    rw [hσ, ← hhP, mul_comm h]
    have : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
  set w : Fin (e + 1) → ℤ :=
    fun k => ⌊(j.val : ℝ) * h * z k⌋ - ⌊(i.val : ℝ) * h * z k⌋ with hw
  have hz0 : ∀ k, 0 ≤ z k := fun k => le_trans zero_le_one (hz k)
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    have : (i.val : ℝ) * h * z k ≤ (j.val : ℝ) * h * z k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hh0.le) (hz0 k)
    have := Int.floor_mono this
    simp only [hw]; omega
  have happ : ∀ k, |σ * z k - w k| < 1 / Q := by
    intro k
    have hc : ⌊(Q:ℝ) * Int.fract ((i.val : ℝ) * h * z k)⌋₊
        = ⌊(Q:ℝ) * Int.fract ((j.val : ℝ) * h * z k)⌋₊ :=
      congrArg Fin.val (congrFun heq k)
    have e1 : σ * z k - w k = Int.fract ((j.val : ℝ) * h * z k)
        - Int.fract ((i.val : ℝ) * h * z k) := by
      simp only [hσ, hw, Int.fract]; push_cast; ring
    rw [e1]
    set a := Int.fract ((i.val : ℝ) * h * z k)
    set b := Int.fract ((j.val : ℝ) * h * z k)
    have ha : 0 ≤ (Q:ℝ) * a := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hb : 0 ≤ (Q:ℝ) * b := mul_nonneg hQr.le (Int.fract_nonneg _)
    have a1 := Nat.floor_le ha
    have a2 := Nat.lt_floor_add_one ((Q:ℝ) * a)
    have b1 := Nat.floor_le hb
    have b2 := Nat.lt_floor_add_one ((Q:ℝ) * b)
    rw [hc] at a1 a2
    rw [lt_div_iff₀ hQr]
    have : |(Q:ℝ) * b - Q * a| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rwa [← mul_sub, abs_mul, abs_of_pos hQr, mul_comm] at this
  obtain ⟨m, hm⟩ := hbig
  have hwm : 0 < w m := by
    have h1 : 2 * ε ≤ σ * z m := by
      rw [← hhP]
      have : (P:ℝ) ≤ z m := by rw [hP]; push_cast; exact hm
      exact mul_le_mul hσh this hPr.le hσ0.le
    have h2 := (abs_lt.1 (happ m)).2
    have : (0:ℝ) < w m := by linarith
    exact_mod_cast this
  -- merge
  set v : Fin (e + 2) → ℝ := Fin.cons 1 z with hv
  set ω : Fin (e + 2) → ℤ := Fin.cons 0 w with hω
  have hv1 : ∀ k, 1 ≤ v k := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [hv]
    · simpa [hv] using hz i
  have hω0 : ∀ k, 0 ≤ ω k := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [hω]
    · simpa [hω] using hw0 i
  have happ' : ∀ k, |(ω k : ℝ) - σ * v k| ≤ 2 * ε := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [hv, hω, abs_of_pos hσ0] using hσε
    · have := le_trans (happ i).le hQε
      rw [abs_sub_comm] at this
      simpa [hv, hω] using this
  set M : Finset (Fin (e + 2)) := Finset.univ.filter fun k => 0 < ω k with hM
  have hMne : M.Nonempty := ⟨m.succ, by simp [hM, hω, hwm]⟩
  set t : ℝ := M.sup' hMne fun k => (v k + 1) / ω k with ht
  obtain ⟨k1, hk1M, hk1⟩ := Finset.exists_mem_eq_sup' hMne fun k => (v k + 1) / (ω k : ℝ)
  set c : Fin (e + 2) → ℝ := fun k => v k - t * ω k with hc
  have hposM : ∀ k ∈ M, (0:ℝ) < ω k := by
    intro k hk
    exact_mod_cast (Finset.mem_filter.1 hk).2
  have hcM : ∀ k ∈ M, c k ≤ -1 := by
    intro k hk
    have h1 : (v k + 1) / ω k ≤ t := Finset.le_sup' (fun k => (v k + 1) / (ω k : ℝ)) hk
    rw [div_le_iff₀ (hposM k hk)] at h1
    simp only [hc]; linarith
  have hck1 : c k1 = -1 := by
    have h1 : t = (v k1 + 1) / ω k1 := hk1
    simp only [hc]
    rw [h1, div_mul_cancel₀ _ (hposM k1 hk1M).ne']; ring
  have hcnot : ∀ k, k ∉ M → c k = v k := by
    intro k hk
    have : ω k = 0 := by
      have h1 : ¬ 0 < ω k := fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have := hω0 k; omega
    simp [hc, this]
  have hge : ∀ k, 1 ≤ |c k| := by
    intro k
    by_cases hk : k ∈ M
    · have := hcM k hk
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [hcnot k hk]; exact le_trans (hv1 k) (le_abs_self _)
  have h0M : (0 : Fin (e + 2)) ∉ M := by simp [hM, hω]
  have hc0 : c 0 = 1 := by rw [hcnot 0 h0M]; simp [hv]
  have hk10 : k1 ≠ 0 := fun h => h0M (h ▸ hk1M)
  have hk1one : |c k1| = 1 := by rw [hck1]; simp
  obtain ⟨j1, hj1⟩ := Fin.exists_succ_eq.2 hk10
  -- the lower-dimensional hypothesis
  obtain ⟨μ, hμ, hμw⟩ := hyp (fun i => |c (j1.succAbove i).succ|) fun i => hge _
  have hl' : 0 < l' := lt_trans hl hll
  obtain ⟨m0, hm0N, hm01, hm02⟩ := hμ
  have hμK : μ ∈ K l' := ⟨m0, hm01, hm02⟩
  have hy : ∀ k, l' ≤ nd (μ * c k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [hc0, mul_one]; exact le_nd_of_mem_K hl' hμK
    · rcases Fin.eq_self_or_eq_succAbove j1 i with h | ⟨i', h⟩
      · have habs : |c i.succ| = 1 := by rw [h, hj1]; exact hk1one
        rcases (abs_eq zero_le_one).1 habs with h1 | h1
        · rw [h1, mul_one]; exact le_nd_of_mem_K hl' hμK
        · rw [h1, mul_neg_one, nd_neg]; exact le_nd_of_mem_K hl' hμK
      · have h1 := le_nd_of_mem_K hl' (hμw i')
        simp only at h1
        rw [h]
        rcases abs_cases (c (j1.succAbove i').succ) with ⟨ha, _⟩ | ⟨ha, _⟩
        · rwa [ha] at h1
        · rwa [ha, mul_neg, nd_neg] at h1
  -- time shift
  set n : ℤ := round (μ * t) with hn
  set f : ℝ := μ * t - n with hf
  have hf2 : |f| ≤ 1 / 2 := by rw [hf, hn]; exact abs_sub_round _
  set lam : ℝ := μ - f * σ with hlam
  have hshift : |f * σ| ≤ ε := by
    rw [abs_mul, abs_of_pos hσ0]
    have := mul_le_mul hf2 hσε hσ0.le (by norm_num : (0:ℝ) ≤ 1 / 2)
    linarith
  have hnd : ∀ k, l ≤ nd (lam * v k) := by
    intro k
    have h1 := nd_le_add (lam * v k) (μ * c k + ((n * ω k : ℤ) : ℝ))
    have h2 : nd (μ * c k + ((n * ω k : ℤ) : ℝ)) = nd (μ * c k) := by
      unfold nd; rw [round_add_intCast]; push_cast; ring_nf
    have h3 : lam * v k - (μ * c k + ((n * ω k : ℤ) : ℝ)) = f * ((ω k : ℝ) - σ * v k) := by
      simp only [hlam, hc, hf]; push_cast; ring
    have h4 : nd (f * ((ω k : ℝ) - σ * v k)) ≤ ε := by
      have h5 : nd (f * ((ω k : ℝ) - σ * v k)) ≤ |f * ((ω k : ℝ) - σ * v k)| := by
        unfold nd
        have := round_le (f * ((ω k : ℝ) - σ * v k)) 0
        simpa using this
      refine le_trans h5 ?_
      rw [abs_mul]
      have := mul_le_mul hf2 (happ' k) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 2)
      linarith
    rw [h2, h3] at h1
    have := hy k
    linarith
  have hsh := abs_le.1 hshift
  have hlo : (m0:ℝ) + l ≤ lam := by simp only [hlam]; linarith [hsh.2]
  have hhi : lam ≤ (m0:ℝ) + 1 - l := by simp only [hlam]; linarith [hsh.1]
  have hlam0 : 0 ≤ lam := by
    have : (0:ℝ) ≤ m0 := Nat.cast_nonneg _
    linarith
  refine ⟨lam, ⟨m0, hm0N, hlo, hhi⟩, fun i => ?_⟩
  have hvi : v i.succ = z i := by simp [hv]
  have := hnd i.succ
  rw [hvi] at this
  exact mem_K_of_le_nd (mul_nonneg hlam0 (hz0 i)) this

/-- At Rifford's levels: radius `T^d`, `T = (d+1)(d+2)/2`, `d = e+1`. Only the covering of all
`(d-1)`-tuples at level `δ_{d-1}` is used. -/
theorem coveringEffective (e N : ℕ)
    (hyp : ∀ w : Fin e → ℝ, (∀ i, 1 ≤ w i) → Covered N (delta e) w)
    (z : Fin (e + 1) → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hbig : ∃ i, (((e : ℝ) + 2) * ((e : ℝ) + 3) / 2) ^ (e + 1) ≤ z i) :
    Covered N (delta (e + 1)) z := by
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg _
  have h2 : delta e ≤ 1 / 2 := by
    unfold delta; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine theoremC_effective e N (delta_pos _) (delta_succ_lt e) h2 hyp z hz ?_
  have hQ : 1 / (2 * (delta e - delta (e + 1))) = (((e + 2) * (e + 3) / 2 : ℕ) : ℝ) := by
    have hev : 2 ∣ (e + 2) * (e + 3) := (Nat.even_mul_succ_self (e + 2)).two_dvd
    rw [Nat.cast_div_charZero hev]
    have a : (e:ℝ) + 2 ≠ 0 := by positivity
    have b : (e:ℝ) + 3 ≠ 0 := by positivity
    have c : delta e - delta (e + 1) = 1 / (((e:ℝ) + 2) * ((e:ℝ) + 3)) := by
      unfold delta; push_cast
      rw [show (e:ℝ) + 1 + 2 = e + 3 by ring, div_sub_div _ _ a b]
      congr 1; ring
    rw [c]; push_cast; field_simp
  rw [hQ, Nat.ceil_natCast]
  have hev : 2 ∣ (e + 2) * (e + 3) := (Nat.even_mul_succ_self (e + 2)).two_dvd
  rw [Nat.cast_div_charZero hev]
  push_cast
  exact hbig

/-- The same with `N = N_{d-1}`. -/
theorem coveringEffective_of_riffordN (e N : ℕ) (hN : riffordN e = (N : ℕ∞))
    (z : Fin (e + 1) → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hbig : ∃ i, (((e : ℝ) + 2) * ((e : ℝ) + 3) / 2) ^ (e + 1) ≤ z i) :
    Covered N (delta (e + 1)) z := by
  have hne : ((fun n : ℕ => (n : ℕ∞)) '' admissible e).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    unfold riffordN at hN
    rw [h] at hN
    simp at hN
  have hmem := csInf_mem hne
  rw [← riffordN, hN] at hmem
  obtain ⟨n, hn, hnN⟩ := hmem
  have : n = N := by simpa using hnN
  subst this
  exact coveringEffective e n hn.2 z hz hbig

/-- Unconditional instance `d = 2`: a speed `≥ 36` gives a lonely time in the first round. -/
theorem coveringEffective_two (z : Fin 2 → ℝ) (hz : ∀ i, 1 ≤ z i) (hbig : ∃ i, 36 ≤ z i) :
    Covered 1 (delta 2) z := by
  refine coveringEffective_of_riffordN 1 1 (by rw [riffordN_one]; rfl) z hz ?_
  norm_num
  obtain ⟨i, hi⟩ := hbig
  exact ⟨i, hi⟩

/-! ## One-round lower bounds: a finite exact check

Speeds are `p_k / D`, the level is `1/n`. The checker walks from `r = a/b = 1/n` to `1 - 1/n`
through open bad arcs `((nA-1)D/(n p_k), (nA+1)D/(n p_k))`. At the listed exceptional times `E`
consecutive arcs only touch. -/

/-- Is the left end `(nA-1)D/(n p)` of the arc before `a/b` (or at it, if `touch`)? -/
def leftOK (n D a b p A : ℕ) : Bool → Bool
  | true => decide (n * A * D * b ≤ a * (n * p) + D * b)
  | false => decide (n * A * D * b < a * (n * p) + D * b)

/-- Best arc `(right numerator, right denominator)` containing `a/b` (strictly on the left unless
`touch`). -/
def bestArc (n D a b : ℕ) (touch : Bool) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | p :: ps =>
    let A := (n * a * p + b * D) / (n * b * D)
    let rn := (n * A + 1) * D
    let rd := n * p
    let best := bestArc n D a b touch ps
    if leftOK n D a b p A touch && decide (a * rd < rn * b) then
      match best with
      | none => some (rn, rd)
      | some (sn, sd) => if sn * rd < rn * sd then some (rn, rd) else some (sn, sd)
    else best

def chk (n D : ℕ) (ps : List ℕ) (E : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    if (n - 1) * b < a * n then true
    else match bestArc n D a b false ps with
      | some (a', b') => chk n D ps E fuel a' b'
      | none =>
        if E.any (fun q => decide (a * q.2 = q.1 * b ∧ 0 < q.2)) then
          match bestArc n D a b true ps with
          | some (a', b') => chk n D ps E fuel a' b'
          | none => false
        else false

lemma bestArc_spec (n D a b : ℕ) (touch : Bool) (ps : List ℕ) (r : ℕ × ℕ)
    (h : bestArc n D a b touch ps = some r) :
    ∃ p ∈ ps, ∃ A : ℕ, r = ((n * A + 1) * D, n * p) ∧
      (if touch then n * A * D * b ≤ a * (n * p) + D * b
        else n * A * D * b < a * (n * p) + D * b) ∧
      a * (n * p) < (n * A + 1) * D * b := by
  induction ps generalizing r with
  | nil => simp [bestArc] at h
  | cons p ps ih =>
    have lift : bestArc n D a b touch ps = some r →
        ∃ q ∈ p :: ps, ∃ A : ℕ, r = ((n * A + 1) * D, n * q) ∧
          (if touch then n * A * D * b ≤ a * (n * q) + D * b
            else n * A * D * b < a * (n * q) + D * b) ∧
          a * (n * q) < (n * A + 1) * D * b := by
      intro h'
      obtain ⟨q, hq, A, h1⟩ := ih r h'
      exact ⟨q, List.mem_cons_of_mem _ hq, A, h1⟩
    simp only [bestArc] at h
    generalize (n * a * p + b * D) / (n * b * D) = A at h
    split at h
    next hc =>
      rw [Bool.and_eq_true] at hc
      have here : r = ((n * A + 1) * D, n * p) →
          ∃ q ∈ p :: ps, ∃ A : ℕ, r = ((n * A + 1) * D, n * q) ∧
            (if touch then n * A * D * b ≤ a * (n * q) + D * b
              else n * A * D * b < a * (n * q) + D * b) ∧
            a * (n * q) < (n * A + 1) * D * b := by
        intro hr
        refine ⟨p, List.mem_cons_self, A, hr, ?_, of_decide_eq_true hc.2⟩
        have h1 := hc.1
        cases touch <;> simpa [leftOK] using h1
      split at h
      next => exact here (Option.some.inj h).symm
      next sn sd hs =>
        split at h
        next => exact here (Option.some.inj h).symm
        next => exact lift (hs.trans h)
    next => exact lift h

lemma nd_lt_of_arc {n D p A : ℕ} (hn : 0 < n) (hD : 0 < D) {t : ℝ}
    (h1 : ((n:ℝ) * A - 1) * D < t * (n * p)) (h2 : t * ((n:ℝ) * p) < ((n:ℝ) * A + 1) * D) :
    nd (t * ((p:ℝ) / D)) < 1 / n := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have h3 : |t * ((p:ℝ) / D) - (A:ℤ)| < 1 / n := by
    have e : t * ((p:ℝ) / D) - (A:ℤ) = (t * (n * p) - n * A * D) / (n * D) := by
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hnr hDr), div_lt_div_iff₀ (mul_pos hnr hDr) hnr, one_mul]
    have : |t * ((n:ℝ) * p) - n * A * D| < D := by
      rw [abs_lt]; constructor <;> linarith
    have := mul_lt_mul_of_pos_right this hnr
    linarith
  exact lt_of_le_of_lt (round_le _ _) h3

lemma chk_spec {n D : ℕ} (hn : 0 < n) (hD : 0 < D) (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p)
    (E : List (ℕ × ℕ)) :
    ∀ (fuel a b : ℕ), 0 < b → chk n D ps E fuel a b = true →
      ∀ t : ℝ, (a:ℝ) / b ≤ t → t ≤ 1 - 1 / n →
        (∃ p ∈ ps, nd (t * ((p:ℝ) / D)) < 1 / n) ∨ ∃ q ∈ E, t = (q.1:ℝ) / q.2 := by
  intro fuel
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  induction fuel with
  | zero => intro a b _ h; simp [chk] at h
  | succ fuel ih =>
    intro a b hb h t hat htn
    have hbr : (0:ℝ) < b := by exact_mod_cast hb
    have hat' : (a:ℝ) ≤ t * b := by rwa [div_le_iff₀ hbr] at hat
    -- one arc step
    have step : ∀ (touch : Bool) (r : ℕ × ℕ), bestArc n D a b touch ps = some r →
        chk n D ps E fuel r.1 r.2 = true → (touch = true → (a:ℝ) / b < t) →
        (∃ p ∈ ps, nd (t * ((p:ℝ) / D)) < 1 / n) ∨ ∃ q ∈ E, t = (q.1:ℝ) / q.2 := by
      intro touch r hr hrec hstrict
      obtain ⟨p, hp, A, rfl, hleft, _⟩ := bestArc_spec n D a b touch ps r hr
      have hp0 := hps p hp
      have hb' : 0 < n * p := Nat.mul_pos hn hp0
      have hbr' : (0:ℝ) < (n:ℝ) * p := by exact_mod_cast hb'
      by_cases hlt : t < (((n * A + 1) * D : ℕ) : ℝ) / ((n * p : ℕ) : ℝ)
      · left
        refine ⟨p, hp, nd_lt_of_arc (A := A) hn hD ?_ ?_⟩
        · have hmain : ((n:ℝ) * A - 1) * D * b < t * (n * p) * b := by
            have hnp : (a:ℝ) * (n * p) ≤ t * b * (n * p) :=
              mul_le_mul_of_nonneg_right hat' hbr'.le
            cases touch with
            | false =>
              simp only [Bool.false_eq_true, if_false] at hleft
              have : (n:ℝ) * A * D * b < a * (n * p) + D * b := by exact_mod_cast hleft
              linarith
            | true =>
              simp only [if_true] at hleft
              have h1 : (n:ℝ) * A * D * b ≤ a * (n * p) + D * b := by exact_mod_cast hleft
              have h2 : (a:ℝ) < t * b := by
                have := hstrict rfl
                rwa [div_lt_iff₀ hbr] at this
              have := mul_lt_mul_of_pos_right h2 hbr'
              linarith
          exact lt_of_mul_lt_mul_right hmain hbr.le
        · rw [lt_div_iff₀ (by exact_mod_cast hb')] at hlt
          push_cast at hlt
          exact hlt
      · exact ih _ _ hb' hrec t (not_lt.1 hlt) htn
    simp only [chk] at h
    split at h
    next hend =>
      exfalso
      have h1 : ((n:ℝ) - 1) * b < a * n := by
        have : (((n - 1) * b : ℕ) : ℝ) < ((a * n : ℕ) : ℝ) := by exact_mod_cast hend
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
        push_cast at this
        exact this
      have h2 : t * n ≤ n - 1 := by
        have := mul_le_mul_of_nonneg_right htn hnr.le
        rwa [sub_mul, one_mul, div_mul_cancel₀ _ hnr.ne'] at this
      have h3 := mul_le_mul_of_nonneg_right hat' hnr.le
      have h4 := mul_le_mul_of_nonneg_right h2 hbr.le
      linarith
    next =>
      split at h
      next a' b' hr => exact step false (a', b') hr h (by simp)
      next =>
        split at h
        next hE =>
          obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 hE
          have hq'' := of_decide_eq_true hq'
          have hq2 : (0:ℝ) < q.2 := by exact_mod_cast hq''.2
          have haq : (a:ℝ) / b = (q.1:ℝ) / q.2 := by
            rw [div_eq_div_iff hbr.ne' hq2.ne']
            exact_mod_cast hq''.1
          split at h
          next a' b' hr =>
            rcases eq_or_lt_of_le hat with heq | hlt
            · exact Or.inr ⟨q, hq, by rw [← heq, haq]⟩
            · exact step true (a', b') hr h (fun _ => hlt)
          next => simp at h
        next => simp at h

/-- The whole first round `[1/n, 1-1/n]` is covered by bad arcs, except for the times in `E`. -/
lemma round_covered {n D : ℕ} (hn : 0 < n) (hD : 0 < D) (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p)
    (E : List (ℕ × ℕ)) (h : chk n D ps E 2000 1 n = true)
    (t : ℝ) (h1 : 1 / (n:ℝ) ≤ t) (h2 : t ≤ 1 - 1 / n) :
    (∃ p ∈ ps, nd (t * ((p:ℝ) / D)) < 1 / n) ∨ ∃ q ∈ E, t = (q.1:ℝ) / q.2 :=
  chk_spec hn hD ps hps E 2000 1 n hn h t (by simpa using h1) h2

/-- Not covered in one round at level `1/n` as soon as the check passes and every exceptional time
is spoiled by some speed of `z`. -/
lemma not_covered_one {d n D : ℕ} (hn : 0 < n) (hD : 0 < D) (ps : List ℕ)
    (hps : ∀ p ∈ ps, 0 < p) (E : List (ℕ × ℕ)) (h : chk n D ps E 2000 1 n = true)
    (z : Fin d → ℝ) (hz : ∀ p ∈ ps, ∃ i, z i = (p:ℝ) / D)
    (hE : ∀ q ∈ E, ∃ i, ∃ m : ℤ, (q.1:ℝ) / q.2 * z i = m) :
    ¬ Covered 1 (1 / (n:ℝ)) z := by
  rintro ⟨t, ⟨k, hk, hk1, hk2⟩, ht⟩
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Nat.cast_zero, zero_add] at hk1 hk2
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hl : (0:ℝ) < 1 / n := by positivity
  rcases round_covered hn hD ps hps E h t hk1 hk2 with ⟨p, hp, hbad⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨i, hi⟩ := hz p hp
    have := le_nd_of_mem_K hl (ht i)
    rw [hi] at this
    linarith
  · obtain ⟨i, m, hm⟩ := hE q hq
    have := le_nd_of_mem_K hl (ht i)
    rw [hm] at this
    simp only [nd, round_intCast, sub_self, abs_zero] at this
    linarith

/-! ## The points -/

def p4 : List ℕ := [287309, 642989, 373548, 490089]
def p5 : List ℕ := [286790, 386602, 477037, 522685, 649034]
def p6 : List ℕ := [642780, 803475, 514224, 369499, 283329, 462079]
def p7 : List ℕ := [379604, 476098, 522923, 683317, 840164, 598915, 1297528]
def p8 : List ℕ := [379832, 837888, 533708, 448151, 1221920, 698240, 1001947, 314127]
def p9 : List ℕ := [947186, 358774, 677798, 804073, 993256, 260825, 1076264, 594633, 424835]
def p10 : List ℕ :=
  [1195502, 558370, 1058513, 814278, 1005289, 728598, 776537, 458650, 629449, 870304]
def p11 : List ℕ :=
  [948891, 1159900, 697068, 894203, 741727, 546057, 1009204, 846210, 614045, 1302670, 796423]

/-- The four times at which the six-speed point reaches `1/9`. -/
def E6 : List (ℕ × ℕ) := [(40000, 289251), (50000, 289251), (140000, 289251), (175000, 289251)]
/-- The six times at which the eight-speed point reaches `1/11`. -/
def E8 : List (ℕ × ℕ) :=
  [(3125, 24002), (1875, 12001), (5000, 12001), (28125, 48004), (8750, 12001), (40625, 48004)]

set_option maxRecDepth 100000 in
lemma chk4 : chk 6 100000 (100000 :: p4) [] 2000 1 6 = true := by decide
set_option maxRecDepth 100000 in
lemma chk5 : chk 7 100000 (100000 :: p5) [] 2000 1 7 = true := by decide
set_option maxRecDepth 100000 in
lemma chk6 : chk 8 100000 (100000 :: p6) [] 2000 1 8 = true := by decide
set_option maxRecDepth 100000 in
lemma chk7 : chk 9 100000 (100000 :: p7) [] 2000 1 9 = true := by decide
set_option maxRecDepth 100000 in
lemma chk8 : chk 10 100000 (100000 :: p8) [] 2000 1 10 = true := by decide
set_option maxRecDepth 100000 in
lemma chk9 : chk 11 100000 (100000 :: p9) [] 2000 1 11 = true := by decide
set_option maxRecDepth 100000 in
lemma chk10 : chk 12 100000 (100000 :: p10) [] 2000 1 12 = true := by decide
set_option maxRecDepth 100000 in
lemma chk11 : chk 13 100000 (100000 :: p11) [] 2000 1 13 = true := by decide
set_option maxRecDepth 100000 in
lemma chk11' : chk 14 100000 (100000 :: p11) [] 2000 1 14 = true := by decide
set_option maxRecDepth 100000 in
lemma chk6' : chk 9 100000 (100000 :: p6) E6 2000 1 9 = true := by decide
set_option maxRecDepth 100000 in
lemma chk8' : chk 11 100000 (100000 :: p8) E8 2000 1 11 = true := by decide

/-- The tuple with speeds `ps_i / 10^5`, padded by `x`. -/
noncomputable def pt (d : ℕ) (ps : List ℕ) (x : ℝ) : Fin d → ℝ :=
  fun i => if h : i.val < ps.length then (ps[i.val] : ℝ) / 100000 else x

lemma pt_one_le {d : ℕ} {ps : List ℕ} {x : ℝ} (hps : ∀ p ∈ ps, 100000 ≤ p) (hx : 1 ≤ x)
    (i : Fin d) : 1 ≤ pt d ps x i := by
  unfold pt
  split
  next h =>
    rw [le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast hps _ (List.getElem_mem h)
  next => exact hx

/-- The point of `ps` (padded with `x`) is not covered in one round at level `1/n`. The unit speed
is the slowest runner: a time in the round is automatically good for it. -/
lemma not_covered_pt {d n : ℕ} (hn : 0 < n) (ps : List ℕ) (hps : ∀ p ∈ ps, 100000 ≤ p)
    (hlen : ps.length ≤ d) (E : List (ℕ × ℕ)) (h : chk n 100000 (100000 :: ps) E 2000 1 n = true)
    (x : ℝ) (hE : ∀ q ∈ E, ∃ i : Fin d, ∃ m : ℤ, (q.1:ℝ) / q.2 * pt d ps x i = m) :
    ¬ Covered 1 (1 / (n:ℝ)) (pt d ps x) := by
  rintro ⟨t, ⟨k, hk, hk1, hk2⟩, ht⟩
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Nat.cast_zero, zero_add] at hk1 hk2
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hl : (0:ℝ) < 1 / n := by positivity
  have hps' : ∀ p ∈ (100000 :: ps), 0 < p := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · norm_num
    · exact lt_of_lt_of_le (by norm_num) (hps p hp)
  rcases round_covered hn (by norm_num) _ hps' E h t hk1 hk2 with ⟨p, hp, hbad⟩ | ⟨q, hq, rfl⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · have h1 := le_nd_of_mem_K hl (show t ∈ K (1 / (n:ℝ)) from
        ⟨0, by push_cast; linarith, by push_cast; linarith⟩)
      have e : t * (((100000:ℕ):ℝ) / ((100000:ℕ):ℝ)) = t := by norm_num
      rw [e] at hbad
      linarith
    · obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.1 hp
      have h1 := le_nd_of_mem_K hl (ht ⟨i, lt_of_lt_of_le hi hlen⟩)
      have e : pt d ps x ⟨i, lt_of_lt_of_le hi hlen⟩ = (p:ℝ) / ((100000:ℕ):ℝ) := by
        unfold pt; rw [dif_pos hi, hip]; norm_num
      rw [e] at h1
      linarith
  · obtain ⟨i, m, hm⟩ := hE q hq
    have h1 := le_nd_of_mem_K hl (ht i)
    rw [hm] at h1
    simp only [nd, round_intCast, sub_self, abs_zero] at h1
    linarith

lemma delta_eq (d n : ℕ) (h : d + 2 = n) : delta d = 1 / (n:ℝ) := by
  subst h; unfold delta; push_cast; ring

lemma two_le_of_point {d : ℕ} (z : Fin d → ℝ) (hz : ∀ i, 1 ≤ z i)
    (h : ¬ Covered 1 (delta d) z) : 2 ≤ riffordN d := by
  unfold riffordN
  apply le_sInf
  rintro _ ⟨n, hn, rfl⟩
  have h1 : n ≠ 1 := fun h1 => h (h1 ▸ hn.2 z hz)
  have h2 : 2 ≤ n := by have := hn.1; omega
  show ((2:ℕ) : ℕ∞) ≤ (n : ℕ∞)
  exact_mod_cast h2

lemma two_le_of_chk (d n : ℕ) (hd : d + 2 = n) (ps : List ℕ) (hps : ∀ p ∈ ps, 100000 ≤ p)
    (hlen : ps.length ≤ d) (h : chk n 100000 (100000 :: ps) [] 2000 1 n = true) :
    2 ≤ riffordN d := by
  refine two_le_of_point (pt d ps 1) (pt_one_le hps le_rfl) ?_
  rw [delta_eq d n hd]
  exact not_covered_pt (by omega) ps hps hlen [] h 1 (by simp)

/-- `N_d ≥ 2` for `4 ≤ d ≤ 12`. -/
theorem two_le_riffordN (d : ℕ) (h4 : 4 ≤ d) (h12 : d ≤ 12) : 2 ≤ riffordN d := by
  interval_cases d
  · exact two_le_of_chk 4 6 rfl p4 (by decide) (by decide) chk4
  · exact two_le_of_chk 5 7 rfl p5 (by decide) (by decide) chk5
  · exact two_le_of_chk 6 8 rfl p6 (by decide) (by decide) chk6
  · exact two_le_of_chk 7 9 rfl p7 (by decide) (by decide) chk7
  · exact two_le_of_chk 8 10 rfl p8 (by decide) (by decide) chk8
  · exact two_le_of_chk 9 11 rfl p9 (by decide) (by decide) chk9
  · exact two_le_of_chk 10 12 rfl p10 (by decide) (by decide) chk10
  · exact two_le_of_chk 11 13 rfl p11 (by decide) (by decide) chk11
  · exact two_le_of_chk 12 14 rfl p11 (by decide) (by decide) chk11'

/-- Twelve speeds: one round fails with the last speed arbitrary. -/
theorem not_oneRound_twelve (R : ℝ) :
    ∃ z : Fin 12 → ℝ, (∀ i, 1 ≤ z i) ∧ (∃ i, R < z i) ∧ ¬ Covered 1 (delta 12) z := by
  refine ⟨pt 12 p11 (max 1 (R + 1)), pt_one_le (by decide) (le_max_left _ _), ⟨11, ?_⟩, ?_⟩
  · have : pt 12 p11 (max 1 (R + 1)) 11 = max 1 (R + 1) := by
      unfold pt; rw [dif_neg (by decide)]
    rw [this]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · rw [delta_eq 12 14 rfl]
    exact not_covered_pt (by omega) p11 (by decide) (by decide) [] chk11' _ (by simp)

/-- Equality case: if `x = M m` and `q.1 * M / q.2` is an integer on `E`, the appended speed `x`
spoils all exceptional times. -/
lemma not_oneRound_of_chk (d n j M : ℕ) (hd : d + 2 = n) (ps : List ℕ)
    (hps : ∀ p ∈ ps, 100000 ≤ p) (hlen : ps.length = j) (hj : j < d) (E : List (ℕ × ℕ))
    (hM : 0 < M) (hE : ∀ q ∈ E, 0 < q.2 ∧ q.2 ∣ q.1 * M)
    (h : chk n 100000 (100000 :: ps) E 2000 1 n = true) (R : ℝ) :
    ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ (∃ i, R < z i) ∧ ¬ Covered 1 (delta d) z := by
  set m : ℕ := ⌈R⌉₊ + 1 with hm
  set x : ℝ := (M:ℝ) * m with hx
  have hm1 : (1:ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hx1 : 1 ≤ x := by rw [hx]; exact one_le_mul_of_one_le_of_one_le hM1 hm1
  have hxR : R < x := by
    have h1 : R < m := by rw [hm]; push_cast; linarith [Nat.le_ceil R]
    have h2 : (m:ℝ) ≤ x := by rw [hx]; exact le_mul_of_one_le_left (by linarith) hM1
    linarith
  have hlast : pt d ps x ⟨j, hj⟩ = x := by
    unfold pt; rw [dif_neg (by simp [hlen])]
  refine ⟨pt d ps x, pt_one_le hps hx1, ⟨⟨j, hj⟩, by rw [hlast]; exact hxR⟩, ?_⟩
  rw [delta_eq d n hd]
  refine not_covered_pt (by omega) ps hps (by omega) E h x fun q hq => ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨hq2, c, hc⟩ := hE q hq
  refine ⟨((c * m : ℕ) : ℤ), ?_⟩
  have hq2' : (q.2:ℝ) ≠ 0 := by exact_mod_cast hq2.ne'
  have hc' : (q.1:ℝ) * M = q.2 * c := by exact_mod_cast hc
  rw [hlast, hx, div_mul_eq_mul_div, ← mul_assoc, hc']
  push_cast
  field_simp

theorem not_oneRound_seven (R : ℝ) :
    ∃ z : Fin 7 → ℝ, (∀ i, 1 ≤ z i) ∧ (∃ i, R < z i) ∧ ¬ Covered 1 (delta 7) z :=
  not_oneRound_of_chk 7 9 6 289251 rfl p6 (by decide) rfl (by norm_num) E6 (by norm_num)
    (by decide) chk6' R

theorem not_oneRound_nine (R : ℝ) :
    ∃ z : Fin 9 → ℝ, (∀ i, 1 ≤ z i) ∧ (∃ i, R < z i) ∧ ¬ Covered 1 (delta 9) z :=
  not_oneRound_of_chk 9 11 8 48004 rfl p8 (by decide) rfl (by norm_num) E8 (by norm_num)
    (by decide) chk8' R

set_option maxRecDepth 100000 in
/-- The six-speed point has one-round level exactly `1/9`: no time of `[1/9, 8/9]` does better than
`1/9`, and the time `40000/289251` attains it. -/
theorem level_six :
    (∀ t : ℝ, 1 / 9 ≤ t → t ≤ 8 / 9 → ∃ p ∈ (100000 :: p6), nd (t * ((p:ℝ) / 100000)) ≤ 1 / 9) ∧
    (∀ p ∈ (100000 :: p6), 1 / 9 ≤ nd ((40000 / 289251 : ℝ) * ((p:ℝ) / 100000))) := by
  have key : ∀ (p : ℕ) (a : ℤ),
      289251 * (9 * a + 1) * 5 ≤ 18 * (p:ℤ) → 18 * (p:ℤ) ≤ 289251 * (9 * a + 8) * 5 →
      1 / 9 ≤ nd ((40000 / 289251 : ℝ) * ((p:ℝ) / 100000)) := by
    intro p a h1 h2
    have e : (40000 / 289251 : ℝ) * ((p:ℝ) / 100000) = 18 * p / (289251 * 45) := by ring
    rw [e]
    have h1' : (289251 : ℝ) * (9 * a + 1) * 5 ≤ 18 * p := by exact_mod_cast h1
    have h2' : 18 * (p:ℝ) ≤ 289251 * (9 * a + 8) * 5 := by exact_mod_cast h2
    have l1 : (a:ℝ) + 1 / 9 ≤ 18 * p / (289251 * 45) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have l2 : 18 * (p:ℝ) / (289251 * 45) ≤ a + 8 / 9 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    have hf : ⌊18 * (p:ℝ) / (289251 * 45)⌋ = a := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    unfold nd
    rw [abs_sub_round_eq_min, Int.fract, hf]
    exact le_min (by linarith) (by linarith)
  constructor
  · intro t h1 h2
    have hps : ∀ p ∈ (100000 :: p6), 0 < p := by decide
    rcases round_covered (n := 9) (D := 100000) (by norm_num) (by norm_num) _ hps E6 chk6' t
        (by simpa using h1) (by norm_num; linarith) with ⟨p, hp, h⟩ | ⟨q, hq, rfl⟩
    · exact ⟨p, hp, by push_cast at h ⊢; linarith⟩
    · refine ⟨642780, by decide, ?_⟩
      have near : ∀ (s : ℝ) (m : ℤ), |s - m| ≤ 1 / 9 → nd s ≤ 1 / 9 :=
        fun s m h => le_trans (round_le s m) h
      simp only [E6, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact near _ 1 (by rw [abs_le]; norm_num)
      · exact near _ 1 (by rw [abs_le]; norm_num)
      · exact near _ 3 (by rw [abs_le]; norm_num)
      · exact near _ 4 (by rw [abs_le]; norm_num)
  · intro p hp
    have hall : ∀ p ∈ (100000 :: p6),
        289251 * (9 * (18 * (p:ℤ) / 13016295) + 1) * 5 ≤ 18 * (p:ℤ) ∧
        18 * (p:ℤ) ≤ 289251 * (9 * (18 * (p:ℤ) / 13016295) + 8) * 5 := by decide
    exact key p _ (hall p hp).1 (hall p hp).2

end CoveringAtInfinity

#print axioms CoveringAtInfinity.theoremC_effective
#print axioms CoveringAtInfinity.coveringEffective
#print axioms CoveringAtInfinity.coveringEffective_of_riffordN
#print axioms CoveringAtInfinity.coveringEffective_two
#print axioms CoveringAtInfinity.two_le_riffordN
#print axioms CoveringAtInfinity.not_oneRound_seven
#print axioms CoveringAtInfinity.not_oneRound_nine
#print axioms CoveringAtInfinity.not_oneRound_twelve
#print axioms CoveringAtInfinity.level_six
