{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveWordInternalDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ; +-zero; +-assoc)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec as V
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MilnorInternalGrading as G
import HopfInvariantOne.Algebra.MilnorProjection as M
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as Paths
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as Mask
import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep as Step

weight : ∀ {n} → Step.Heights n → ℕ
weight V.[] = 0
weight (h V.∷ hs) = G.xiDegree h + weight hs
sum : ∀ {n} → V.Vec ℕ n → ℕ
sum V.[] = 0
sum (a V.∷ as) = a + sum as

private
  add : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  add a b c d = solveℕ!
  raise : ∀ x → G.xiDegree (suc x) ≡ G.xiDegree x + M.twoPower x
  raise x = let k = G.xiDegree x in sym (Cubical.Data.Nat.+-suc k k) ∙ cong (k +_) (G.xiDegree-plus-one x)
  advance : ∀ {n} (xs : Step.Heights n) bs → weight (Step.apply xs bs) ≡ weight xs + Step.cost xs bs
  advance V.[] V.[] = refl
  advance (h V.∷ xs) (false V.∷ bs) = cong (G.xiDegree h +_) (advance xs bs) ∙ +-assoc (G.xiDegree h) (weight xs) (Step.cost xs bs)
  advance (h V.∷ xs) (true V.∷ bs) = cong₂ _+_ (raise h) (advance xs bs) ∙ add _ _ _ _
  missing : ∀ {n} (xs hs : Step.Heights n) → ¬ (weight xs ≡ weight hs) → Paths.Boolean.match xs hs ≡ false
  missing {n} xs hs wrong with V.VecPath.discreteA→discreteVecA discreteℕ n xs hs
  ... | no _ = refl
  ... | yes p = Empty.rec (wrong (cong weight p))

run-off-degree : ∀ {p n} (w : V.Vec ℕ p) (xs hs : Step.Heights n)
  → ¬ (weight xs + sum w ≡ weight hs) → Paths.Boolean.run w (λ ys → Paths.Boolean.match ys hs) xs ≡ false
run-off-degree V.[] xs hs wrong = missing xs hs λ eq → wrong (+-zero (weight xs) ∙ eq)
run-off-degree {n = n} (a V.∷ w) xs hs wrong = Mask.empty n _ each
  where
  each : ∀ bs → Mask.gate (Step.cost xs bs) a (Paths.Boolean.run w (λ ys → Paths.Boolean.match ys hs) (Step.apply xs bs)) ≡ false
  each bs = decide (discreteℕ (Step.cost xs bs) a)
    where
    decide : Cubical.Relation.Nullary.Dec (Step.cost xs bs ≡ a) → Mask.gate (Step.cost xs bs) a (Paths.Boolean.run w (λ ys → Paths.Boolean.match ys hs) (Step.apply xs bs)) ≡ false
    decide (no ne) = Mask.off _ _ _ ne
    decide (yes e) = Mask.on _ _ _ e ∙ run-off-degree w (Step.apply xs bs) hs (λ eq → wrong
      (+-assoc (weight xs) a (sum w) ∙ cong (_+ sum w) (cong (weight xs +_) (sym e) ∙ sym (advance xs bs)) ∙ eq))

zero-weight : ∀ n → weight (V.replicate {n = n} 0) ≡ 0
zero-weight zero = refl
zero-weight (suc n) = zero-weight n
