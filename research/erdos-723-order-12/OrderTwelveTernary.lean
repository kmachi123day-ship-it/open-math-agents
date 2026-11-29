import Mathlib.Combinatorics.Configuration
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-!
# Small supports of ternary words in a projective plane of order twelve

A ternary word is given by its sets of points labelled 1 and -1.
For a word in the dual of the incidence code, the two counts on every line
are congruent modulo three. Local incidence counts bound the support.
-/

namespace OrderTwelveTernary

open Configuration Finset
open scoped Classical

noncomputable section

variable {P L : Type*} [Membership P L]

/-- The number of points of the given set on the line. -/
def onLine (S : Finset P) (l : L) : ℕ :=
  (S.filter (· ∈ l)).card

/-- One unit of excess for every three units by which the weighted
count on a line exceeds the minimum of three. -/
private def excess (S T : Finset P) (l : L) : ℕ :=
  (onLine S l + 2 * onLine T l) / 3 - 1

private theorem onLine_pos {S : Finset P} {l : L} :
    0 < onLine S l ↔ ∃ x ∈ S, x ∈ l := by
  simp [onLine, Finset.card_pos, Finset.nonempty_def]

private theorem onLine_pos_of_mem {S : Finset P} {l : L} {x : P}
    (hx : x ∈ S) (hl : x ∈ l) : 0 < onLine S l :=
  onLine_pos.mpr ⟨x, hx, hl⟩

private theorem atom_count {a b : ℕ} (h : a % 3 = b % 3) (ha : 0 < a) :
    a + 2 * b = 3 * ((a + 2 * b) / 3 - 1) + 3 := by omega

private theorem line_count {S T : Finset P} {l : L}
    (h : onLine S l % 3 = onLine T l % 3) (hS : 0 < onLine S l) :
    onLine S l + 2 * onLine T l = 3 * excess S T l + 3 :=
  atom_count h hS

variable [Fintype L]

private def pencil (x : P) : Finset L :=
  univ.filter (x ∈ ·)

variable [Fintype P] [ProjectivePlane P L]

private theorem card_pencil (horder : ProjectivePlane.order P L = 12) (x : P) :
    (pencil (L := L) x).card = 13 := by
  have h := ProjectivePlane.lineCount_eq L x
  rw [horder, Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

private theorem pencil_filter (horder : ProjectivePlane.order P L = 12) (x y : P) :
    ((pencil (L := L) x).filter (y ∈ ·)).card = 1 + if y = x then 12 else 0 := by
  by_cases h : y = x
  · subst y
    rw [if_pos rfl]
    have heq : ((pencil (L := L) x).filter (x ∈ ·)) = pencil x := by
      ext l
      simp [pencil]
    rw [heq, card_pencil horder]
  · rw [if_neg h, Nat.add_zero]
    have hxy : x ≠ y := Ne.symm h
    let l : L := HasLines.mkLine hxy
    have hl := HasLines.mkLine_ax (L := L) hxy
    have heq : ((pencil (L := L) x).filter (y ∈ ·)) = {l} := by
      ext m
      simp only [mem_filter, pencil, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hxm, hym⟩
        exact (Nondegenerate.eq_or_eq hxm hym hl.1 hl.2).resolve_left hxy
      · rintro rfl
        exact hl
    rw [heq, card_singleton]

private theorem sum_onLine_pencil (horder : ProjectivePlane.order P L = 12)
    (S : Finset P) (x : P) :
    ∑ l ∈ pencil (L := L) x, onLine S l = S.card + if x ∈ S then 12 else 0 := by
  simp only [onLine, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, pencil_filter horder, Finset.sum_add_distrib]
  simp

private theorem sum_excess_pencil (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    {x : P} (hx : x ∈ S) (ht : x ∉ T) :
    S.card + 2 * T.card = 27 + 3 * ∑ l ∈ pencil (L := L) x, excess S T l := by
  have hs :
      (∑ l ∈ pencil (L := L) x, (onLine S l + 2 * onLine T l)) =
        ∑ l ∈ pencil (L := L) x, (3 * excess S T l + 3) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hxl : x ∈ l := (mem_filter.mp hl).2
    exact line_count (h l) (onLine_pos_of_mem hx hxl)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_onLine_pencil horder S x,
    sum_onLine_pencil horder T x, if_pos hx, if_neg ht, Finset.sum_const,
    card_pencil horder, nsmul_eq_mul] at hs
  omega

omit [Fintype P] [ProjectivePlane P L] in
private theorem sum_onLine_mul (S : Finset P) (f : L → ℕ) :
    (∑ l : L, onLine S l * f l) =
      ∑ x ∈ S, ∑ l ∈ pencil (L := L) x, f l := by
  simp only [onLine, Finset.card_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [pencil, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp_all

omit [Fintype P] [ProjectivePlane P L] in
private theorem excess_le_pencil_sum (x : P) {l : L} (hl : x ∈ l) (S T : Finset P) :
    excess S T l ≤ ∑ m ∈ pencil (L := L) x, excess S T m := by
  apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
  simp [pencil, hl]

private theorem line_sum_of_point {S T : Finset P} (hd : Disjoint S T)
    (horder : ProjectivePlane.order P L = 12)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3) {x : P} (hx : x ∈ S) :
    S.card + 2 * T.card = 27 + 3 * ∑ l ∈ pencil (L := L) x, excess S T l :=
  sum_excess_pencil horder h hx (fun ht => (Finset.disjoint_left.mp hd) hx ht)

/-- Every nonempty ternary dual support in order twelve has at least eighteen points. -/
theorem support_at_least_eighteen (horder : ProjectivePlane.order P L = 12)
    (S T : Finset P) (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hn : S.Nonempty ∨ T.Nonempty) :
    18 ≤ S.card + T.card := by
  rcases hn with ⟨x, hx⟩ | ⟨y, hy⟩
  · have hs := line_sum_of_point hd horder h hx
    by_cases ht : T.Nonempty
    · obtain ⟨y, hy⟩ := ht
      have ht := line_sum_of_point hd.symm horder (fun l => (h l).symm) hy
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty] at hs ⊢
      omega
  · have ht := line_sum_of_point hd.symm horder (fun l => (h l).symm) hy
    by_cases hs : S.Nonempty
    · obtain ⟨x, hx⟩ := hs
      have hs := line_sum_of_point hd horder h hx
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty] at ht ⊢
      omega

/-- At support size eighteen there are nine points of each sign,
and any line meeting the support is a same-sign triple or an opposite-sign pair. -/
theorem support_eighteen_structure (horder : ProjectivePlane.order P L = 12)
    (S T : Finset P) (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hn : S.card + T.card = 18) :
    S.card = 9 ∧ T.card = 9 ∧
      ∀ l : L, (onLine S l, onLine T l) ∈
        ({(0, 0), (1, 1), (3, 0), (0, 3)} : Finset (ℕ × ℕ)) := by
  have hnonempty : ∀ (A B : Finset P), Disjoint A B →
      (∀ l : L, onLine A l % 3 = onLine B l % 3) →
      A.card + B.card = 18 → A.Nonempty := by
    intro A B hab hbal hsize
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, zero_add] at hsize
    have hB : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hB
    have hk := line_sum_of_point hab.symm horder (fun l => (hbal l).symm) hy
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty] at hk
    omega
  obtain ⟨x, hx⟩ := hnonempty S T hd h hn
  obtain ⟨y, hy⟩ := hnonempty T S hd.symm (fun l => (h l).symm) (by omega)
  have hs := line_sum_of_point hd horder h hx
  have ht := line_sum_of_point hd.symm horder (fun l => (h l).symm) hy
  have hS : S.card = 9 := by omega
  have hT : T.card = 9 := by omega
  refine ⟨hS, hT, fun l => ?_⟩
  by_cases hp : 0 < onLine S l
  · obtain ⟨p, hpS, hpl⟩ := onLine_pos.mp hp
    have hsum := line_sum_of_point hd horder h hpS
    have hel := excess_le_pencil_sum p hpl S T
    have hl := line_count (h l) hp
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  · by_cases hq : 0 < onLine T l
    · obtain ⟨q, hqT, hql⟩ := onLine_pos.mp hq
      have hsum := line_sum_of_point hd.symm horder (fun m => (h m).symm) hqT
      have hel := excess_le_pencil_sum q hql T S
      have hl := line_count (h l).symm hq
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      omega
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      omega

omit [Fintype P] [ProjectivePlane P L] in
private theorem sum_two_le_pencil_sum (x : P) {l m : L} (hl : x ∈ l) (hm : x ∈ m)
    (hlm : l ≠ m) (S T : Finset P) :
    excess S T l + excess S T m ≤ ∑ n ∈ pencil (L := L) x, excess S T n := by
  rw [← Finset.sum_pair hlm (f := excess S T)]
  exact Finset.sum_le_sum_of_subset (by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · simp [pencil, hl]
    · obtain rfl := Finset.mem_singleton.mp hn
      simp [pencil, hm])

private theorem no_six_fifteen (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hS : S.card = 6) (hT : T.card = 15) : False := by
  obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hxt : x ∉ T := Finset.disjoint_left.mp hd hx
  have hle :
      (∑ l ∈ pencil (L := L) x, onLine T l) ≤ ∑ _l ∈ pencil (L := L) x, 1 := by
    apply Finset.sum_le_sum
    intro l hl
    by_cases ht : 0 < onLine T l
    · obtain ⟨y, hy, hyl⟩ := onLine_pos.mp ht
      have hsum := line_sum_of_point hd.symm horder (fun m => (h m).symm) hy
      have hle := excess_le_pencil_sum y hyl T S
      have ha := onLine_pos_of_mem hx (mem_filter.mp hl).2
      have hm := line_count (h l).symm ht
      omega
    · omega
  rw [sum_onLine_pencil horder, if_neg hxt, Finset.sum_const_nat (fun _ _ => rfl),
    card_pencil horder] at hle
  omega

omit [Fintype L] [Fintype P] in
private theorem onLine_filter_le_one (S : Finset P) {l m : L} (hne : l ≠ m) :
    onLine (S.filter (· ∈ l)) m ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
  have ⟨hqS, hqm⟩ := Finset.mem_filter.mp hq
  exact (Nondegenerate.eq_or_eq (Finset.mem_filter.mp hpS).2
    (Finset.mem_filter.mp hqS).2 hpm hqm).resolve_right hne

omit [Fintype L] [Fintype P] [ProjectivePlane P L] in
private theorem onLine_filter_succ_le (S : Finset P) {x : P} (hx : x ∈ S)
    {l m : L} (hnl : x ∉ l) (hm : x ∈ m) :
    onLine (S.filter (· ∈ l)) m + 1 ≤ onLine S m := by
  have hnot : x ∉ (S.filter (· ∈ l)).filter (· ∈ m) := by simp [hnl]
  rw [onLine, ← Finset.card_insert_of_notMem hnot]
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact mem_filter.mpr ⟨hx, hm⟩
  · obtain ⟨hp', hpm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp').1, hpm⟩

private theorem find_large_pure_line (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hS : S.card = 9) (hT : T.card = 12) :
    ∃ l : L, 6 ≤ onLine S l ∧ onLine T l = 0 := by
  have hsumS :
      (∑ l : L, onLine S l * excess S T l) = 18 := by
    rw [sum_onLine_mul]
    rw [Finset.sum_const_nat (m := 2) (by
      intro x hx
      have := line_sum_of_point hd horder h hx
      omega), hS]
  have hsumT :
      (∑ l : L, onLine T l * excess T S l) = 12 := by
    rw [sum_onLine_mul]
    rw [Finset.sum_const_nat (m := 1) (by
      intro x hx
      have := line_sum_of_point hd.symm horder (fun m => (h m).symm) hx
      omega), hT]
  by_contra hnone
  have hle : (∑ l : L, onLine S l * excess S T l) ≤
      ∑ l : L, onLine T l * excess T S l := by
    apply Finset.sum_le_sum
    intro l _
    by_cases hs : 0 < onLine S l
    · have hlineS := line_count (h l) hs
      by_cases ht : 0 < onLine T l
      · obtain ⟨x, hx, hxl⟩ := onLine_pos.mp ht
        have hsum := line_sum_of_point hd.symm horder (fun m => (h m).symm) hx
        have hle := excess_le_pencil_sum x hxl T S
        have hlineT := line_count (h l).symm ht
        have hcases :
            (onLine S l = 1 ∧ onLine T l = 1 ∧ excess S T l = 0 ∧ excess T S l = 0) ∨
            (onLine S l = 1 ∧ onLine T l = 4 ∧ excess S T l = 2 ∧ excess T S l = 1) ∨
            (onLine S l = 2 ∧ onLine T l = 2 ∧ excess S T l = 1 ∧ excess T S l = 1) := by omega
        rcases hcases with ⟨ha, hb, he, hf⟩ | ⟨ha, hb, he, hf⟩ | ⟨ha, hb, he, hf⟩ <;>
          simp [ha, hb, he, hf]
      · have hzero : onLine T l = 0 := by omega
        have hlt : onLine S l < 6 := by
          by_contra! hge
          exact hnone ⟨l, hge, hzero⟩
        have he : excess S T l = 0 := by omega
        simp [he]
    · have hz : onLine S l = 0 := by omega
      simp [hz]
  omega

private theorem all_on_large_pure_line (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hS : S.card = 9) (hT : T.card = 12) {m : L} (hm : 6 ≤ onLine S m) :
    ∀ x ∈ S, x ∈ m := by
  intro x hx
  by_contra hxm
  let B : Finset P := S.filter (· ∈ m)
  have hxB : x ∉ B := by simp [B, hxm]
  have hBc : B.card = onLine S m := rfl
  have hle : (∑ l ∈ pencil (L := L) x, (2 * onLine B l + 1)) ≤
      ∑ l ∈ pencil (L := L) x, (onLine S l + excess S T l) := by
    apply Finset.sum_le_sum
    intro l hl
    have hxl : x ∈ l := (Finset.mem_filter.mp hl).2
    have hne : m ≠ l := by intro he; exact hxm (he ▸ hxl)
    have hc := onLine_filter_le_one S hne
    have hcs := onLine_filter_succ_le S hx hxm hxl
    change onLine B l ≤ 1 at hc
    change onLine B l + 1 ≤ onLine S l at hcs
    have hpos := onLine_pos_of_mem hx hxl
    have hline := line_count (h l) hpos
    omega
  have hsum : (∑ l ∈ pencil (L := L) x, excess S T l) = 2 := by
    have := line_sum_of_point hd horder h hx
    omega
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_onLine_pencil horder B x,
    sum_onLine_pencil horder S x, if_pos hx, if_neg hxB, Finset.sum_const,
    card_pencil horder, nsmul_eq_mul, hsum] at hle
  omega

private theorem no_nine_twelve (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hS : S.card = 9) (hT : T.card = 12) : False := by
  obtain ⟨m, hlarge, hmT⟩ := find_large_pure_line horder hd h hS hT
  have hcol := all_on_large_pure_line horder hd h hS hT hlarge
  have hmS : onLine S m = 9 := by
    unfold onLine
    rw [Finset.filter_true_of_mem hcol, hS]
  have hme : excess S T m = 2 := by
    simp [excess, hmS, hmT]
  have hmixed (l : L) (ha : 0 < onLine S l) (hb : 0 < onLine T l) :
      onLine S l = 1 ∧ onLine T l = 1 := by
    obtain ⟨x, hx, hxl⟩ := onLine_pos.mp ha
    have hne : m ≠ l := by intro eq; rw [← eq, hmT] at hb; omega
    have hle := sum_two_le_pencil_sum x (hcol x hx) hxl hne S T
    have hsum := line_sum_of_point hd horder h hx
    have hline := line_count (h l) ha
    omega
  have hlarge_at (x : P) (hx : x ∈ T) : ∃ l : L, x ∈ l ∧ onLine T l = 6 := by
    have hsum : (∑ l ∈ pencil (L := L) x, excess T S l) = 1 := by
      have := line_sum_of_point hd.symm horder (fun m => (h m).symm) hx
      omega
    obtain ⟨l, hl, hpos⟩ := Finset.sum_pos_iff.mp (by omega :
      0 < ∑ l ∈ pencil (L := L) x, excess T S l)
    have hxl : x ∈ l := (Finset.mem_filter.mp hl).2
    have hle := excess_le_pencil_sum x hxl T S
    have hb := onLine_pos_of_mem hx hxl
    have hline := line_count (h l).symm hb
    have ha : onLine S l = 0 := by
      by_contra! ha
      have ⟨ha, hb⟩ := hmixed l (by omega) hb
      omega
    exact ⟨l, hxl, by omega⟩
  have hdisjoint (l n : L) (hne : l ≠ n)
      (hl : onLine T l = 6) (hn : onLine T n = 6) :
      Disjoint (T.filter (· ∈ l)) (T.filter (· ∈ n)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hn'
    obtain ⟨hxT, hxl⟩ := Finset.mem_filter.mp hx
    have hxn := (Finset.mem_filter.mp hn').2
    have hsum := line_sum_of_point hd.symm horder (fun m => (h m).symm) hxT
    have hle := sum_two_le_pencil_sum x hxl hxn hne T S
    have hl' := line_count (h l).symm (by omega)
    have hn' := line_count (h n).symm (by omega)
    omega
  obtain ⟨x, hx⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, hxl, hl⟩ := hlarge_at x hx
  have hy : ∃ y ∈ T, y ∉ l := by
    by_contra! ha
    unfold onLine at hl
    rw [Finset.filter_true_of_mem ha, hT] at hl
    omega
  obtain ⟨y, hy, hyl⟩ := hy
  obtain ⟨n, hyn, hn⟩ := hlarge_at y hy
  have hne : l ≠ n := by intro he; exact hyl (he ▸ hyn)
  have hxy : x ≠ y := by intro he; exact hyl (he ▸ hxl)
  have hunion : (T.filter (· ∈ l)) ∪ (T.filter (· ∈ n)) = T := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · rw [Finset.card_union_of_disjoint (hdisjoint l n hne hl hn), hT]
      change 12 ≤ onLine T l + onLine T n
      omega
  let k : L := HasLines.mkLine hxy
  obtain ⟨hxk, hyk⟩ := HasLines.mkLine_ax (L := L) hxy
  have hkl : l ≠ k := by intro he; exact hyl (he ▸ hyk)
  have hxn : x ∉ n := (Finset.disjoint_left.mp (hdisjoint l n hne hl hn))
    (Finset.mem_filter.mpr ⟨hx, hxl⟩) ∘ fun hxn => Finset.mem_filter.mpr ⟨hx, hxn⟩
  have hkn : n ≠ k := by intro he; exact hxn (he ▸ hxk)
  have hb_le : onLine T k ≤ 2 := by
    conv_lhs => rw [← hunion]
    unfold onLine
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · change onLine (T.filter (· ∈ l)) k + onLine (T.filter (· ∈ n)) k ≤ 2
      have hleft := onLine_filter_le_one T hkl
      have hright := onLine_filter_le_one T hkn
      omega
    · exact (hdisjoint l n hne hl hn).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hb_ge : 1 < onLine T k :=
    Finset.one_lt_card_iff.mpr ⟨x, y, Finset.mem_filter.mpr ⟨hx, hxk⟩,
      Finset.mem_filter.mpr ⟨hy, hyk⟩, hxy⟩
  by_cases ha : 0 < onLine S k
  · have ⟨_, hab⟩ := hmixed k ha (by omega)
    omega
  · have hmod := h k
    omega

/-- No ternary word orthogonal to every line of a plane of order twelve has support size 21. -/
theorem no_support_twenty_one (horder : ProjectivePlane.order P L = 12)
    (S T : Finset P) (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3) :
    S.card + T.card ≠ 21 := by
  intro hsize
  have ordered (A B : Finset P) (hab : Disjoint A B)
      (hbal : ∀ l : L, onLine A l % 3 = onLine B l % 3)
      (hn : A.card + B.card = 21) (hAB : A.card ≤ B.card) : False := by
    obtain ⟨y, hy⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have hB := line_sum_of_point hab.symm horder (fun l => (hbal l).symm) hy
    have hA : A.card = 6 ∨ A.card = 9 := by omega
    rcases hA with hA | hA
    · exact no_six_fifteen horder hab hbal hA (by omega)
    · exact no_nine_twelve horder hab hbal hA (by omega)
  rcases le_total S.card T.card with hle | hle
  · exact ordered S T hd h hsize hle
  · exact ordered T S hd.symm (fun l => (h l).symm) (by omega) hle

private theorem sum_onLine_sq (horder : ProjectivePlane.order P L = 12) (S : Finset P) :
    (∑ l : L, onLine S l ^ 2) = S.card ^ 2 + 12 * S.card := by
  simp only [pow_two, sum_onLine_mul, sum_onLine_pencil horder]
  rw [Finset.sum_const_nat (m := S.card + 12) (fun x hx => by simp [hx])]
  ring

private theorem sum_onLine_mul_disjoint (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (hd : Disjoint S T) :
    (∑ l : L, onLine S l * onLine T l) = S.card * T.card := by
  simp only [sum_onLine_mul, sum_onLine_pencil horder]
  exact Finset.sum_const_nat (fun _ hx => by simp [Finset.disjoint_left.mp hd hx])

/-- The square-moment identity makes every ternary dual support a multiple of three. -/
theorem three_dvd_support (horder : ProjectivePlane.order P L = 12)
    (S T : Finset P) (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3) :
    3 ∣ S.card + T.card := by
  have hnorm : (∑ l : L, (onLine S l + 2 * onLine T l) ^ 2) =
      (S.card + 2 * T.card) ^ 2 + 12 * (S.card + 4 * T.card) := by
    calc
      _ = (∑ l : L, onLine S l ^ 2)
          + 4 * (∑ l : L, onLine S l * onLine T l)
          + 4 * (∑ l : L, onLine T l ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [sum_onLine_sq horder, sum_onLine_sq horder, sum_onLine_mul_disjoint horder hd]
        ring
  have hdvd_lines : 9 ∣ ∑ l : L, (onLine S l + 2 * onLine T l) ^ 2 := by
    apply Finset.dvd_sum
    intro l _
    have hp := h l
    have hmultiple : 3 ∣ onLine S l + 2 * onLine T l :=
      Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨a, ha⟩ := hmultiple
    refine ⟨a ^ 2, ?_⟩
    rw [ha]
    ring
  have hdvd_sum : 3 ∣ S.card + 2 * T.card := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rcases S.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · rcases T.eq_empty_or_nonempty with ht | ⟨x, hx⟩
      · simp [hs, ht]
      · have hk := line_sum_of_point hd.symm horder (fun l => (h l).symm) hx
        rw [hs, Finset.card_empty] at hk ⊢
        omega
    · have hk := line_sum_of_point hd horder h hx
      omega
  obtain ⟨a, ha⟩ := hdvd_lines
  obtain ⟨b, hb⟩ := hdvd_sum
  have hsq : (S.card + 2 * T.card) ^ 2 = 9 * b ^ 2 := by
    rw [hb]
    ring
  rw [hnorm, hsq] at ha
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

/-- Under twenty-four, eighteen is the only possible nonzero ternary dual support size. -/
theorem support_eighteen_or_at_least_twenty_four (horder : ProjectivePlane.order P L = 12)
    (S T : Finset P) (hd : Disjoint S T)
    (h : ∀ l : L, onLine S l % 3 = onLine T l % 3)
    (hn : S.Nonempty ∨ T.Nonempty) :
    S.card + T.card = 18 ∨ 24 ≤ S.card + T.card := by
  have hlower := support_at_least_eighteen horder S T hd h hn
  have hnot := no_support_twenty_one horder S T hd h
  have hthree := Nat.dvd_iff_mod_eq_zero.mp (three_dvd_support horder S T hd h)
  omega

omit [Fintype L] in
private theorem onLine_erase_intersection {x : P} {l m : L} (hl : x ∈ l) (hne : l ≠ m) :
    onLine (((univ : Finset P).filter (· ∈ l)).erase x) m =
      if x ∈ m then 0 else 1 := by
  let p : P := HasPoints.mkPoint hne
  obtain ⟨hpL, hpM⟩ := HasPoints.mkPoint_ax (P := P) hne
  have hfiber :
      (((univ : Finset P).filter (· ∈ l)).erase x).filter (· ∈ m) = ({p} : Finset P).erase x := by
    ext y
    simp only [mem_filter, mem_erase, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨hne', hyL⟩, hyM⟩
      exact ⟨hne', (Nondegenerate.eq_or_eq hyL hpL hyM hpM).resolve_right hne⟩
    · rintro ⟨hne', rfl⟩
      exact ⟨⟨hne', hpL⟩, hpM⟩
  rw [onLine, hfiber]
  by_cases hx : x ∈ m
  · have hxp : x = p := (Nondegenerate.eq_or_eq hl hpL hx hpM).resolve_right hne
    rw [if_pos hx, hxp]
    simp
  · have hxp : x ≠ p := by intro he; exact hx (he ▸ hpM)
    simp [hx, hxp]

/-- The difference of two distinct line incidence vectors has support size twenty-four. -/
theorem exists_support_twenty_four (horder : ProjectivePlane.order P L = 12) :
    ∃ S T : Finset P, Disjoint S T ∧
      (∀ l : L, onLine S l % 3 = onLine T l % 3) ∧ S.card + T.card = 24 := by
  have hcardL := ProjectivePlane.card_lines P L
  rw [horder] at hcardL
  obtain ⟨l, m, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card L)
  let x : P := HasPoints.mkPoint hne
  obtain ⟨hxL, hxM⟩ := HasPoints.mkPoint_ax (P := P) hne
  let S : Finset P := (univ.filter (· ∈ l)).erase x
  let T : Finset P := (univ.filter (· ∈ m)).erase x
  have hcard (n : L) (hxn : x ∈ n) :
      ((univ.filter (· ∈ n)).erase x).card = 12 := by
    have h := ProjectivePlane.pointCount_eq P n
    rw [horder, Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hpos : x ∈ (univ.filter (· ∈ n)) := mem_filter.mpr ⟨mem_univ _, hxn⟩
    have := Finset.card_erase_add_one hpos
    omega
  have hS : S.card = 12 := hcard l hxL
  have hT : T.card = 12 := hcard m hxM
  refine ⟨S, T, ?_, ?_, by omega⟩
  · apply Finset.disjoint_left.mpr
    intro y hyS hyT
    have ⟨hyx, hyS⟩ := Finset.mem_erase.mp hyS
    have ⟨_, hyT⟩ := Finset.mem_erase.mp hyT
    exact hyx ((Nondegenerate.eq_or_eq (Finset.mem_filter.mp hyS).2 hxL
      (Finset.mem_filter.mp hyT).2 hxM).resolve_right hne)
  · intro n
    by_cases hnL : n = l
    · subst n
      have hnS : onLine S l = 12 := by
        unfold onLine
        rw [Finset.filter_true_of_mem, hS]
        intro y hy
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
      have hnT : onLine T l = 0 := by
        rw [onLine_erase_intersection hxM (Ne.symm hne), if_pos hxL]
      simp [hnS, hnT]
    · by_cases hnM : n = m
      · subst n
        have hnT : onLine T m = 12 := by
          unfold onLine
          rw [Finset.filter_true_of_mem, hT]
          intro y hy
          exact (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
        have hnS : onLine S m = 0 := by rw [onLine_erase_intersection hxL hne, if_pos hxM]
        simp [hnS, hnT]
      · have hnS : onLine S n = if x ∈ n then 0 else 1 :=
          onLine_erase_intersection hxL (Ne.symm hnL)
        have hnT : onLine T n = if x ∈ n then 0 else 1 :=
          onLine_erase_intersection hxM (Ne.symm hnM)
        rw [hnS, hnT]

/-- A plane of order twelve must have ternary dual minimum support eighteen or twenty-four. -/
theorem ternary_dual_minimum_support (horder : ProjectivePlane.order P L = 12) :
    ∃ d : ℕ, (d = 18 ∨ d = 24) ∧
      (∃ S T : Finset P, Disjoint S T ∧
        (∀ l : L, onLine S l % 3 = onLine T l % 3) ∧ S.card + T.card = d) ∧
      ∀ S T : Finset P, Disjoint S T →
        (∀ l : L, onLine S l % 3 = onLine T l % 3) →
        (S.Nonempty ∨ T.Nonempty) → d ≤ S.card + T.card := by
  by_cases hex : ∃ S T : Finset P, Disjoint S T ∧
      (∀ l : L, onLine S l % 3 = onLine T l % 3) ∧ S.card + T.card = 18
  · exact ⟨18, Or.inl rfl, hex, support_at_least_eighteen horder⟩
  · refine ⟨24, Or.inr rfl, exists_support_twenty_four horder, ?_⟩
    intro S T hd h hn
    rcases support_eighteen_or_at_least_twenty_four horder S T hd h hn with h18 | h24
    · exact False.elim (hex ⟨S, T, hd, h, h18⟩)
    · exact h24

private theorem pencil_saturated (horder : ProjectivePlane.order P L = 12)
    {S T : Finset P} (hS : S.card = 9) (hT : T.card = 9) (hd : Disjoint S T)
    (hmax : ∀ m : L, 0 < onLine S m → onLine S m + 2 * onLine T m ≤ 3)
    {l : L} (hpos : 0 < onLine S l) :
    onLine S l + 2 * onLine T l = 3 := by
  obtain ⟨x, hx, hxl⟩ := onLine_pos.mp hpos
  have hxT := Finset.disjoint_left.mp hd hx
  by_contra! hn
  have hlt : (∑ m ∈ pencil (L := L) x, (onLine S m + 2 * onLine T m)) <
      ∑ _m ∈ pencil (L := L) x, 3 := by
    apply Finset.sum_lt_sum
    · intro m hm
      exact hmax m (onLine_pos_of_mem hx (Finset.mem_filter.mp hm).2)
    · exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩, by
        have := hmax l hpos
        omega⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_onLine_pencil horder S x,
    sum_onLine_pencil horder T x, if_pos hx, if_neg hxT, Finset.sum_const,
    card_pencil horder, nsmul_eq_mul, hS, hT] at hlt
  omega

/-- A support of size eighteen is equivalent to two disjoint nine-point triple
systems in which a secant of either system is disjoint from the other. -/
theorem balance_iff_disjoint_triple_systems (horder : ProjectivePlane.order P L = 12)
    (S T : Finset P) (hd : Disjoint S T) (hS : S.card = 9) (hT : T.card = 9) :
    (∀ l : L, onLine S l % 3 = onLine T l % 3) ↔
      ∀ l : L, (2 ≤ onLine S l → onLine S l = 3 ∧ onLine T l = 0) ∧
        (2 ≤ onLine T l → onLine T l = 3 ∧ onLine S l = 0) := by
  constructor
  · intro h l
    have hcases := (support_eighteen_structure horder S T hd h (by omega)).2.2 l
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hcases
    omega
  · intro h l
    have hmax (m : L) (hp : 0 < onLine S m) : onLine S m + 2 * onLine T m ≤ 3 := by
      have ⟨hss, htt⟩ := h m
      omega
    have hmax' (m : L) (hp : 0 < onLine T m) : onLine T m + 2 * onLine S m ≤ 3 := by
      have ⟨hss, htt⟩ := h m
      omega
    by_cases hs : 0 < onLine S l
    · have := pencil_saturated horder hS hT hd hmax hs
      omega
    · by_cases ht : 0 < onLine T l
      · have := pencil_saturated horder hT hS hd.symm hmax' ht
        omega
      · omega

end

end OrderTwelveTernary
