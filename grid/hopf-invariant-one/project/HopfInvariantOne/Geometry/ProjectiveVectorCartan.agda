{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveVectorCartan where

-- Identify the literal finite sum over height-vector masks with the
-- sparse Cartan action on actual projective factor monomials.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-zero; +-comm; ∸+; discreteℕ; snotz; znots)
import Cubical.Data.Nat.Order as N
open N using (_≤_; _<_; ≤SumLeft; <≤-trans; <-irrefl; ≤-∸-+-cancel)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; ⊕-identityʳ)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
open import HopfInvariantOne.Algebra.MilnorInternalGrading using (xiDegree-plus-one)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Choices; cost; apply)
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as P
import HopfInvariantOne.Geometry.ProjectiveDyadicExpansion as D
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M

open import HopfInvariantOne.Geometry.ProjectiveLabeledVector public using (monomial)

private
  gate-shift : ∀ p k i b → p ≤ i → P.gate (p + k) i b ≡ P.gate k (i ∸ p) b
  gate-shift p k i b le with discreteℕ (p + k) i
  ... | yes e = sym (P.on k (i ∸ p) b (sym (∸+ k p) ∙ cong (_∸ p) e))
  ... | no ne = sym (P.off k (i ∸ p) b (λ e → ne
    (cong (p +_) e ∙ +-comm p (i ∸ p) ∙ ≤-∸-+-cancel le)))

  raised : ∀ {n} p i (xs : Heights n) (f : Heights n → Bool) → p ≤ i →
    P.total n (λ bs → P.gate (p + cost xs bs) i (f (apply xs bs))) ≡ P.step (i ∸ p) xs f
  raised {n} p i xs f le = P.congruent n _ _ (λ bs → gate-shift p (cost xs bs) i (f (apply xs bs)) le)
  unavailable : ∀ {n} p i (xs : Heights n) (f : Heights n → Bool) → i < p →
    P.total n (λ bs → P.gate (p + cost xs bs) i (f (apply xs bs))) ≡ false
  unavailable {n} p i xs f lt = P.empty n _ (λ bs → P.off (p + cost xs bs) i (f (apply xs bs)) (λ e → <-irrefl
    (<≤-trans lt (subst (p ≤_) e (≤SumLeft {n = p} {k = cost xs bs})))))

  branches : ∀ {n} i h (xs : Heights n) (f : Heights (suc n) → Bool) →
    P.step i (h ∷ xs) f ≡ D.choices i (twoPower h) (P.step i xs (λ ys → f (h ∷ ys))) (P.step (i ∸ twoPower h) xs (λ ys → f (suc h ∷ ys)))
  branches {n} i h xs f with i N.≟ twoPower h
  ... | N.lt lt = cong (_⊕ P.step i xs (λ ys → f (h ∷ ys))) (unavailable (twoPower h) i xs (λ ys → f (suc h ∷ ys)) lt)
  ... | N.eq eq = cong (_⊕ P.step i xs (λ ys → f (h ∷ ys))) (raised (twoPower h) i xs (λ ys → f (suc h ∷ ys)) (N.≤-reflexive (sym eq)))
  ... | N.gt gt = cong (_⊕ P.step i xs (λ ys → f (h ∷ ys))) (raised (twoPower h) i xs (λ ys → f (suc h ∷ ys)) (N.<-weaken gt))

  one-single : ∀ {L} (l : L) h i (f : M.Monomial L → Bool) →
    P.step i (h ∷ []) (λ ys → f (monomial (l ∷ []) ys)) ≡ D.sparse i (M.single l h) f
  one-single l h zero f = cong₂ _⊕_
    (P.off (p + 0) 0 (f (M.single l (suc h))) (λ e → snotz (xiDegree-plus-one h ∙ sym (+-zero p) ∙ e))) (P.on 0 0 (f (M.single l h)) refl)
    where p = twoPower h
  one-single l h (suc i) f with discreteℕ (suc i) (twoPower h)
  ... | yes e = cong₂ _⊕_ (P.on (twoPower h + 0) (suc i) (f (M.single l (suc h))) (+-zero (twoPower h) ∙ sym e)) (P.off 0 (suc i) (f (M.single l h)) znots) ∙ ⊕-identityʳ (f (M.single l (suc h)))
  ... | no ne = cong₂ _⊕_ (P.off (twoPower h + 0) (suc i) (f (M.single l (suc h))) (λ e → ne (sym e ∙ +-zero (twoPower h)))) (P.off 0 (suc i) (f (M.single l h)) znots)

one : ∀ {L r} i (ls : Vec L (suc r)) xs (f : M.Monomial L → Bool) →
  P.step i xs (λ ys → f (monomial ls ys)) ≡ D.sparse i (monomial ls xs) f
one {r = zero} i (l ∷ []) (h ∷ []) f = one-single l h i f
one {r = suc r} i (l ∷ ls) (h ∷ hs) f = branches i h hs (λ ys → f (monomial (l ∷ ls) ys)) ∙
  cong₂ (D.choices i (twoPower h)) (one i ls hs (λ m → f (M.append m l h)))
    (one (i ∸ twoPower h) ls hs (λ m → f (M.append m l (suc h))))
