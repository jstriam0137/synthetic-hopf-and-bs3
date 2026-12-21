{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaSixteen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import KappaResolution
open E using (generator) renaming (sum to _⊕_; square to sq)
S₁₆ : E.Term 34
S₁₆ = ((sq 8 (generator (4 , tt))) ⊕ ((sq 6 (sq 2 (generator (4 , tt)))) ⊕ ((sq 12 (generator (2 , tt))) ⊕ ((sq 13 (generator (1 , tt))) ⊕ ((sq 15 (generator (0 , tt))) ⊕ ((sq 13 (sq 2 (generator (0 , tt)))) ⊕ (sq 12 (sq 3 (generator (0 , tt))))))))))
S₁₆′ : P.Term 34
S₁₆′ = (P.sum (P.square 8 e₈) (P.sum (P.square 6 (P.square 2 e₈)) (P.sum (P.square 12 e₄) (P.sum (P.square 13 e₃) (P.sum (P.square 15 e₁) (P.sum (P.square 13 (P.square 2 e₁)) (P.square 12 (P.square 3 e₁))))))))
T₁₇′ : E.Term 35
T₁₇′ = ((sq 1 S₁₆) ⊕ ((sq 4 (sq 2 S₁₁)) ⊕ ((sq 8 S₉) ⊕ ((sq 6 (sq 2 S₉)) ⊕ ((sq 6 (sq 3 S₈)) ⊕ ((sq 12 S₅) ⊕ ((sq 10 (sq 2 S₅)) ⊕ ((sq 9 (sq 3 S₅)) ⊕ ((sq 8 (sq 4 S₅)) ⊕ ((sq 11 (sq 2 S₄)) ⊕ ((sq 9 (sq 4 S₄)) ⊕ ((sq 15 S₂) ⊕ ((sq 13 (sq 2 S₂)) ⊕ (sq 12 (sq 3 S₂)))))))))))))))
abstract
  closes₁₆ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
    P.evaluate (CohomologySquares X) g S₁₆′ ≡ 0ₕ∙ 34
  closes₁₆ X = P.At.vanishes X S₁₆′ (λ { (0 , _) → refl ; (suc _ , ()) })
  closes₁₇ : (X : Pointed₀) (g : E.Generators (CohomologySquares X)) →
    E.evaluate (CohomologySquares X) g T₁₇′ ≡ 0ₕ∙ 35
  closes₁₇ X = E.At.vanishes X T₁₇′ (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
