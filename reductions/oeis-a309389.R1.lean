import OMAStatements.S_oeis_a309389

-- Reduction oeis-a309389.R1 of oeis-a309389
-- Credit: @yuyumao128

/-! Reduce Navarrete and Orellana's fixed-point conjecture for A309389 to showing
that every dangerous blocker `p * d` (with `(q - 1) / 2 = k * d`, `p ≤ 2 * k`, `k < p`)
has already been used before index `q - 1`, split by `p % 4 = 1` (where all odd primes
`q ≤ 3 * p + 1` are proved fixed) and `p % 4 = 3` (where all odd primes `q ≤ 2 * p + 1`
are proved fixed). -/

namespace OMA.R_oeis_a309389_R1

open OMA.S_oeis_a309389

private def product (p i : ℕ) := p * (i * (i + 1) / 2)

theorem first {p : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a) : a 0 = 1 := by
  have hu : a 0 ≤ 1 := (ha 0).2 ⟨by decide, one_dvd _, by simp⟩
  exact le_antisymm hu (ha 0).1.1


/-- Each positive number d has been used by the end of the first 2d terms. -/
theorem prefix_used {p : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a) (d : ℕ)
    (hd : 0 < d) : ∃ j < 2*d, a j = d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_contra! h
    let i := 2*d - 1
    have hi : i < 2*d := by omega
    have hdiv : d ∣ i * (i+1) / 2 := by
      rw [show i+1 = 2*d by omega, mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact dvd_mul_left d i
    have hu : a i ≤ d := (ha i).2
      ⟨hd, dvd_mul_of_dvd_right hdiv p, fun j hj => h j (hj.trans hi)⟩
    have ht := lt_of_le_of_ne hu (h i hi)
    obtain ⟨j, hj, he⟩ := ih (a i) ht (ha i).1.1
    exact (ha i).1.2.2 j (by omega) he

/-- At a prime index the only obstruction is a still unused multiple of p
whose complementary factor in m lies in the indicated short interval. -/
theorem miss_iff {p m : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a)
    (hp : p.Prime) (hq : (2*m+1).Prime) (hne : 2*m+1 ≠ p) :
    a (2*m) ≠ 2*m+1 ↔
      ∃ k d : ℕ, m = k*d ∧ p ≤ 2*k ∧ k < p ∧ 0 < d ∧
        ∀ j < 2*m, a j ≠ p*d := by
  have hq2 := hq.two_le
  have hm : 0 < m := by omega
  have ht : 2*m * (2*m+1) / 2 = (2*m+1)*m := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_comm m]
  have fresh : ∀ j < 2*m, a j ≠ 2*m+1 := by
    intro j hj he
    by_cases hz : j = 0
    · rw [hz, first ha] at he
      omega
    have hd := (ha j).1.2.1
    rw [he] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact hne ((hp.dvd_iff_eq hq.ne_one).mp hd).symm
    have hjd := hd.trans (Nat.div_dvd_of_dvd (Nat.two_dvd_mul_add_one j))
    rcases hq.dvd_mul.mp hjd with h | h
    · exact (not_le.mpr (by omega)) (Nat.le_of_dvd (by omega : 0 < j) h)
    · exact (not_le.mpr (by omega)) (Nat.le_of_dvd (by omega : 0 < j+1) h)
  constructor
  · intro h
    have hu : a (2*m) ≤ 2*m+1 := (ha (2*m)).2
      ⟨hq.pos, by rw [ht]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _, fresh⟩
    have hl := lt_of_le_of_ne hu h
    obtain ⟨hpos, hd, hused⟩ := (ha (2*m)).1
    have hgt : m < a (2*m) := by
      by_contra! hle
      obtain ⟨j, hj, he⟩ := prefix_used ha _ hpos
      exact hused j (by omega) he
    rw [ht, mul_left_comm] at hd
    have hc := hq.coprime_iff_not_dvd.mpr
      (show ¬2*m+1 ∣ a (2*m) from fun h' => hl.not_ge (Nat.le_of_dvd hpos h'))
    have hd' := hc.symm.dvd_of_dvd_mul_left hd
    have hpdiv : p ∣ a (2*m) := by
      by_contra hf
      exact hgt.not_ge (Nat.le_of_dvd hm
        ((hp.coprime_iff_not_dvd.mpr hf).symm.dvd_of_dvd_mul_left hd'))
    obtain ⟨d, he⟩ := hpdiv
    rw [he] at hd' hpos hgt hl hused
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd'
    rw [mul_comm d] at hk
    have hdpos : 0 < d := Nat.pos_of_mul_pos_left hpos
    rw [hk] at hl hgt
    refine ⟨k, d, hk, ?_, ?_, hdpos, hused⟩
    · exact le_of_mul_le_mul_right (by rw [mul_assoc]; omega : p*d ≤ 2*k*d) hdpos
    · exact lt_of_mul_lt_mul_right hgt (Nat.zero_le d)
  · rintro ⟨k, d, hk, hpk, _, hd, hf⟩
    have le : a (2*m) ≤ p*d := (ha (2*m)).2
      ⟨Nat.mul_pos hp.pos hd, by
        rw [ht]
        exact Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_right ⟨k, hk.trans (mul_comm _ _)⟩ _), hf⟩
    have hle := Nat.mul_le_mul_right d hpk
    rw [mul_assoc, ← hk] at hle
    omega

/-- Every smaller prime is fixed. -/
theorem fixes_below {p q : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a)
    (hp : p.Prime) (hq : q.Prime) (ho : Odd q) (hlt : q < p) : a (q-1) = q := by
  obtain ⟨m, rfl⟩ := ho
  rw [Nat.add_sub_cancel]
  by_contra h
  obtain ⟨k,d,hk,hpk,_,hd,_⟩ := (miss_iff ha hp hq hlt.ne).mp h
  have : k ≤ m := hk ▸ Nat.le_mul_of_pos_right k hd
  omega

/-- At positive indices the product itself is fresh. The first two indices
use 1 and p. This also rules out nonexistence as a source of counterexamples. -/
theorem greedy_exists {p : ℕ} (hp : p.Prime) : ∃ a, IsGreedy p a := by
  classical
  let step := fun (i : ℕ) (f : ∀ j, j < i → ℕ) =>
    sInf {x : ℕ | 0 < x ∧ x ∣ product p i ∧ ∀ j, ∀ h : j < i, f j h ≠ x}
  let a : ℕ → ℕ := Nat.strongRec step
  have pos : ∀ i : ℕ, 0 < i → 1 ≤ i * (i+1) / 2 := by
    intro i hi
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    nlinarith
  refine ⟨a, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let S := {x : ℕ | 0 < x ∧ x ∣ product p i ∧ ∀ j < i, a j ≠ x}
    have nonempty : S.Nonempty := by
      by_cases hi : i = 0
      · exact ⟨1, by decide, one_dvd _, by simp [hi]⟩
      have hi' : 1 < product p i :=
        lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ (pos i (by omega)))
      refine ⟨product p i, by omega, dvd_refl _, ?_⟩
      intro j hj
      have h := ih j hj
      by_cases hj' : j = 0
      · have hu : a j ≤ 1 := h.2 ⟨by decide, one_dvd _, by simp [hj']⟩
        omega
      have hjp : 0 < product p j := Nat.mul_pos hp.pos (pos j (by omega))
      have hlt : j * (j+1) / 2 < i * (i+1) / 2 := by
        have : j * (j+1) + 2 ≤ i * (i+1) := by nlinarith
        omega
      exact (lt_of_le_of_lt (Nat.le_of_dvd hjp h.1.2.1)
        (Nat.mul_lt_mul_of_pos_left hlt hp.pos)).ne
    have he : a i = sInf S := Nat.strongRec_eq step i
    change IsLeast S (a i)
    rw [he]
    exact ⟨Nat.sInf_mem nonempty, fun _ hx => Nat.sInf_le hx⟩

/-- The value at index 1 precludes a blocker with d = 1. -/
theorem second {p : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a) (hp : p.Prime) :
    a 1 = p := by
  have h := (ha 1).1
  have hn := h.2.2 0 (by decide)
  rw [first ha] at hn
  exact (hp.dvd_iff_eq hn.symm).mp (by simpa using h.2.1) |>.symm

/-- Only primes strictly above 2p+1 need to be tested. -/
theorem fixed_through_double {p q : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a)
    (hp : p.Prime) (hq : q.Prime) (ho : Odd q) (hne : q ≠ p) (hop : Odd p)
    (hle : q ≤ 2*p+1) : a (q-1) = q := by
  obtain ⟨m,rfl⟩ := ho
  rw [Nat.add_sub_cancel]
  by_contra h
  obtain ⟨k,d,hk,hpk,_,hd,hf⟩ := (miss_iff ha hp hq hne).mp h
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have ne : d ≠ 1 := by
    rintro rfl
    exact hf 1 (by omega) (by simpa using second ha hp)
  have hge := Nat.mul_le_mul_left k (show 2 ≤ d by omega)
  have hk' : 2*k ≤ m := by omega
  have : p = 2*k := by omega
  obtain ⟨r, hr⟩ := hop
  omega

/-- When p is 1 modulo 4, even the blocker 2p has disappeared by term p.
At index p-1 any smaller candidate other than p would divide (p-1)/2. -/
theorem twice_used {p r : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a)
    (hp : p.Prime) (hr : p = 4*r+1) : ∃ j < p, a j = p*2 := by
  have hp2 := hp.two_le
  have ht : 4*r * (4*r+1) / 2 = p*(2*r) := by
    rw [hr, show 4*r = 2*(2*r) by ring, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring
  by_contra! hn
  have hle : a (4*r) ≤ p*2 := (ha _).2 ⟨by omega, by
    rw [ht]
    exact Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
    fun j hj => hn j (by omega)⟩
  have hlt := lt_of_le_of_ne hle (hn (4*r) (by omega))
  obtain ⟨hpos,hd,hnew⟩ := (ha (4*r)).1
  have hnp : ¬p ∣ a (4*r) := by
    rintro ⟨v,hv⟩
    have hsmall := lt_of_mul_lt_mul_left (hv ▸ hlt : p*v < p*2) (Nat.zero_le _)
    have hv' : v = 1 := by
      have := Nat.pos_of_mul_pos_left (hv ▸ hpos : 0 < p*v)
      omega
    exact hnew 1 (by omega) (by rw [hv,hv',mul_one,second ha hp])
  have hc := (hp.coprime_iff_not_dvd.mpr hnp).symm
  rw [ht] at hd
  have hdiv := hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left hd)
  have hbound := Nat.le_of_dvd (by omega : 0 < 2*r) hdiv
  obtain ⟨j,hj,he⟩ := prefix_used ha _ hpos
  exact hnew j (by omega) he

theorem fixed_through_triple {p q r : ℕ} {a : ℕ → ℕ} (ha : IsGreedy p a)
    (hp : p.Prime) (hr : p = 4*r+1) (hq : q.Prime) (ho : Odd q) (hne : q ≠ p)
    (hle : q ≤ 3*p+1) : a (q-1) = q := by
  obtain ⟨m,rfl⟩ := ho
  rw [Nat.add_sub_cancel]
  by_contra h
  obtain ⟨k,d,hk,hpk,_,hd,hf⟩ := (miss_iff ha hp hq hne).mp h
  have hp2 := hp.two_le
  have hkm : k ≤ m := hk ▸ Nat.le_mul_of_pos_right k hd
  have hne1 : d ≠ 1 := by
    rintro rfl
    exact hf 1 (by omega) (by simpa using second ha hp)
  have hne2 : d ≠ 2 := by
    rintro rfl
    obtain ⟨j,hj,he⟩ := twice_used ha hp hr
    exact hf j (by omega) he
  have hge := Nat.mul_le_mul_left k (show 3 ≤ d by omega)
  omega

/-- For sufficiently large primes `p ≡ 1 (mod 4)`, every dangerous blocker `p * d`
for an odd prime `q > 3 * p + 1` is already used before index `q - 1`. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p % 4 = 1 →
    ∀ a : ℕ → ℕ, IsGreedy p a →
      ∀ q : ℕ, q.Prime → Odd q → 3 * p + 1 < q →
        ∀ k d : ℕ, (q - 1) / 2 = k * d → p ≤ 2 * k → k < p → 0 < d →
          ∃ j < q - 1, a j = p * d

/-- For sufficiently large primes `p ≡ 3 (mod 4)`, every dangerous blocker `p * d`
for an odd prime `q > 2 * p + 1` is already used before index `q - 1`. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p % 4 = 3 →
    ∀ a : ℕ → ℕ, IsGreedy p a →
      ∀ q : ℕ, q.Prime → Odd q → 2 * p + 1 < q →
        ∀ k d : ℕ, (q - 1) / 2 = k * d → p ≤ 2 * k → k < p → 0 < d →
          ∃ j < q - 1, a j = p * d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309389.main := by
  rintro ⟨P1, hP1⟩ ⟨P2, hP2⟩
  refine ⟨max P1 P2, ?_⟩
  intro p hP hp ho
  obtain ⟨a, ha⟩ := greedy_exists hp
  refine ⟨a, ha, ?_⟩
  intro q hq hqo hne
  obtain ⟨m, hm⟩ := hqo
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨t, ht⟩ := ho
    omega
  rcases hp_mod with h1 | h3
  · by_cases hle : q ≤ 3 * p + 1
    · have hp4 : ∃ r, p = 4 * r + 1 := ⟨p / 4, by omega⟩
      obtain ⟨r, hr⟩ := hp4
      exact fixed_through_triple ha hp hr hq ⟨m, hm⟩ hne hle
    · by_contra hmiss
      have hqm : q = 2 * m + 1 := hm
      have hsub : q - 1 = 2 * m := by omega
      rw [hsub] at hmiss
      obtain ⟨k, d, hmkd, hpk, hkp, hd, hunused⟩ := (miss_iff ha hp (hqm ▸ hq) (hqm ▸ hne)).mp (by rw [← hqm]; exact hmiss)
      have hdiv2 : (q - 1) / 2 = k * d := by omega
      obtain ⟨j, hj, hjeq⟩ := hP1 p (le_trans (le_max_left _ _) hP) hp h1 a ha q hq ⟨m, hm⟩ (by omega) k d hdiv2 hpk hkp hd
      exact hunused j (by omega) hjeq
  · by_cases hle : q ≤ 2 * p + 1
    · exact fixed_through_double ha hp hq ⟨m, hm⟩ hne ho hle
    · by_contra hmiss
      have hqm : q = 2 * m + 1 := hm
      have hsub : q - 1 = 2 * m := by omega
      rw [hsub] at hmiss
      obtain ⟨k, d, hmkd, hpk, hkp, hd, hunused⟩ := (miss_iff ha hp (hqm ▸ hq) (hqm ▸ hne)).mp (by rw [← hqm]; exact hmiss)
      have hdiv2 : (q - 1) / 2 = k * d := by omega
      obtain ⟨j, hj, hjeq⟩ := hP2 p (le_trans (le_max_right _ _) hP) hp h3 a ha q hq ⟨m, hm⟩ (by omega) k d hdiv2 hpk hkp hd
      exact hunused j (by omega) hjeq

end OMA.R_oeis_a309389_R1
