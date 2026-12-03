{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.DyadicExponents where

-- Width-free arithmetic for finite multisets of arbitrary natural
-- exponents. Distinct exponent lists with equal sums of powers have
-- the same members; a shorter list cannot represent a squarefree list.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order hiding (eq; lt; gt)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.DyadicSparseSums as Sparse
import HopfInvariantOne.Algebra.SquarefreeRectangles as M
import HopfInvariantOne.Algebra.MayBinaryWeight as W
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)

value : List ℕ → ℕ
value [] = 0
value (i ∷ xs) = twoPower i + value xs
Bounded : ℕ → List ℕ → Type₀
Bounded b [] = Unit
Bounded b (i ∷ xs) = (i < b) × Bounded b xs
Absent : ℕ → List ℕ → Type₀
Absent i [] = Unit
Absent i (j ∷ xs) = (¬ (i ≡ j)) × Absent i xs
Fresh : List ℕ → Type₀
Fresh [] = Unit
Fresh (i ∷ xs) = Absent i xs × Fresh xs
Member : ℕ → List ℕ → Type₀
Member i [] = ⊥
Member i (j ∷ xs) = (i ≡ j) ⊎ Member i xs

width : List ℕ → ℕ
width [] = 0
width (i ∷ xs) = Nat.max (suc i) (width xs)
weaken : (xs : List ℕ) {a b : ℕ} → a ≤ b → Bounded a xs → Bounded b xs
weaken [] le bounds = tt
weaken (i ∷ xs) le bounds = ≤-trans (bounds .fst) le , weaken xs le (bounds .snd)
bounded : (xs : List ℕ) → Bounded (width xs) xs
bounded [] = tt
bounded (i ∷ xs) = left-≤-max {m = suc i} {n = width xs} , weaken xs (right-≤-max {n = width xs} {m = suc i}) (bounded xs)

module InWidth (b : ℕ) where
  private module B = Sparse.InWidth b
  encode : (xs : List ℕ) → Bounded b xs → List (F.Fin b)
  encode [] _ = []
  encode (i ∷ xs) (bound , bs) = FP.fromℕ' b i bound ∷ encode xs bs
  size : (xs : List ℕ) (bs : Bounded b xs) → length (encode xs bs) ≡ length xs
  size [] _ = refl
  size (i ∷ xs) (_ , bs) = cong suc (size xs bs)
  correct : (xs : List ℕ) (bs : Bounded b xs) → B.value (encode xs bs) ≡ value xs
  correct [] _ = refl
  correct (i ∷ xs) (bi , bs) = cong₂ _+_ (cong twoPower (FP.toFromId' b i bi)) (correct xs bs)
  clear : (i : ℕ) (bi : i < b) (xs : List ℕ) (bs : Bounded b xs) → Absent i xs
    → M.lookup b (B.mask (encode xs bs)) (FP.fromℕ' b i bi) ≡ false
  clear i bi [] _ _ = M.lookup-empty b _
  clear i bi (j ∷ xs) (bj , bs) (ne , absent) = Sparse.set-away (FP.fromℕ' b j bj) (FP.fromℕ' b i bi) (B.mask (encode xs bs))
    (λ e → ne (sym (FP.toFromId' b i bi) ∙ cong F.toℕ (sym e) ∙ FP.toFromId' b j bj)) ∙ clear i bi xs bs absent
  encode-fresh : (xs : List ℕ) (bs : Bounded b xs) → Fresh xs → B.Fresh (encode xs bs)
  encode-fresh [] _ _ = tt
  encode-fresh (i ∷ xs) (bi , bs) (fa , fs) = clear i bi xs bs fa , encode-fresh xs bs fs

  bit-to-member : (i : F.Fin b) (xs : List ℕ) (bs : Bounded b xs)
    → M.lookup b (B.mask (encode xs bs)) i ≡ true → Member (F.toℕ i) xs
  bit-to-member i [] bs e = Empty.rec (false≢true (sym (M.lookup-empty b i) ∙ e))
  bit-to-member i (j ∷ xs) (bj , bs) e with FP.discreteFin (FP.fromℕ' b j bj) i
  ... | yes same = inl (cong F.toℕ (sym same) ∙ FP.toFromId' b j bj)
  ... | no ne = inr (bit-to-member i xs bs (sym (Sparse.set-away _ i (B.mask (encode xs bs)) ne) ∙ e))

  member-bit : (i : F.Fin b) (xs : List ℕ) (bs : Bounded b xs)
    → Member (F.toℕ i) xs → M.lookup b (B.mask (encode xs bs)) i ≡ true
  member-bit i (j ∷ xs) (bj , bs) (inl ix) = cong (M.lookup b (B.mask (encode (j ∷ xs) (bj , bs)))) (FP.inj-toℕ (ix ∙ sym (FP.toFromId' b j bj)))
    ∙ Sparse.set-here _ (B.mask (encode xs bs))
  member-bit i (j ∷ xs) (bj , bs) (inr mem) with FP.discreteFin (FP.fromℕ' b j bj) i
  ... | yes same = cong (M.lookup b (B.mask (encode (j ∷ xs) (bj , bs)))) (sym same) ∙ Sparse.set-here _ (B.mask (encode xs bs))
  ... | no ne = Sparse.set-away _ i (B.mask (encode xs bs)) ne ∙ member-bit i xs bs mem

popcount : (xs : List ℕ) → Fresh xs → W.popcount (value xs) ≡ length xs
popcount xs fs = cong W.popcount (sym (InWidth.correct b xs bs)) ∙ Sparse.InWidth.exact b (InWidth.encode b xs bs) (InWidth.encode-fresh b xs bs fs) ∙ InWidth.size b xs bs
  where b = width xs; bs = bounded xs
at-most : (xs : List ℕ) → W.popcount (value xs) ≤ length xs
at-most xs = subst2 _≤_ (cong W.popcount (InWidth.correct b xs bs)) (InWidth.size b xs bs) (Sparse.InWidth.at-most b (InWidth.encode b xs bs))
  where b = width xs; bs = bounded xs

shorter-impossible : (xs ys : List ℕ) → Fresh xs → length ys < length xs → value xs ≡ value ys → ⊥
shorter-impossible xs ys fs bound eq = <-irrefl (≤-trans bound (subst (_≤ length ys) (cong W.popcount (sym eq) ∙ popcount xs fs) (at-most ys)))

private
  member-bound : (xs : List ℕ) {b i : ℕ} → Bounded b xs → Member i xs → i < b
  member-bound (j ∷ xs) (bj , bs) (inl eq) = subst (_< _) (sym eq) bj
  member-bound (j ∷ xs) (bj , bs) (inr mem) = member-bound xs bs mem

same-members : (xs ys : List ℕ) → Fresh xs → Fresh ys → value xs ≡ value ys
  → (i : ℕ) → Member i xs → Member i ys
same-members xs ys fx fy equal i mem = subst (λ t → Member t ys) (FP.toFromId' b i bi)
  (InWidth.bit-to-member b ind ys by (sym (cong (λ mask → M.lookup b mask ind) mask-equal)
    ∙ InWidth.member-bit b ind xs bx (subst (λ t → Member t xs) (sym (FP.toFromId' b i bi)) mem)))
  where
  b = Nat.max (width xs) (width ys)
  bx : Bounded b xs
  bx = weaken xs (left-≤-max {m = width xs} {n = width ys}) (bounded xs)
  by : Bounded b ys
  by = weaken ys (right-≤-max {n = width ys} {m = width xs}) (bounded ys)
  bi : i < b
  bi = member-bound xs {b = b} {i = i} bx mem
  ind = FP.fromℕ' b i bi
  mask-equal = Sparse.InWidth.equal-support b (InWidth.encode b xs bx) (InWidth.encode b ys by)
    (InWidth.encode-fresh b xs bx fx) (InWidth.encode-fresh b ys by fy)
    (InWidth.correct b xs bx ∙ equal ∙ sym (InWidth.correct b ys by))
