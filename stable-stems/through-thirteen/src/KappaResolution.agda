{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaResolution where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

-- Part of the Steenrod resolution of Cη, based in degree 18.
-- Each operation is indexed by internal degree. We retain only
-- the rows involved in the relation in degree 18.


d : Fin 1 → ℕ
d (_ , _) = 18
module P = Layer d
module PRows where
  open P using (generator) renaming (sum to _⊕_; square to sq)
  e₁ : P.Term 19
  e₁ = (sq 1 (generator (0 , tt)))
  e₃ : P.Term 21
  e₃ = (sq 3 (generator (0 , tt)))
  e₄ : P.Term 22
  e₄ = (sq 4 (generator (0 , tt)))
  e₆ : P.Term 24
  e₆ = (sq 4 (sq 2 (generator (0 , tt))))
  e₈ : P.Term 26
  e₈ = (sq 8 (generator (0 , tt)))
open PRows public

e : Fin 5 → ℕ
e (0 , _) = 19
e (1 , _) = 21
e (2 , _) = 22
e (3 , _) = 24
e (suc (suc (suc (suc (_)))) , _) = 26
module E = Layer e
module ERows where
  open E using (generator) renaming (sum to _⊕_; square to sq)
  S₂ : E.Term 20
  S₂ = (sq 1 (generator (0 , tt)))
  S₄ : E.Term 22
  S₄ = (sq 1 (generator (1 , tt)))
  S₅ : E.Term 23
  S₅ = ((sq 1 (generator (2 , tt))) ⊕ ((sq 2 (generator (1 , tt))) ⊕ (sq 4 (generator (0 , tt)))))
  S₇ : E.Term 25
  S₇ = ((sq 1 (generator (3 , tt))) ⊕ (sq 4 (generator (1 , tt))))
  S₈ : E.Term 26
  S₈ = ((sq 2 (generator (3 , tt))) ⊕ ((sq 4 (generator (2 , tt))) ⊕ (sq 7 (generator (0 , tt)))))
  S₉ : E.Term 27
  S₉ = ((sq 1 (generator (4 , tt))) ⊕ ((sq 5 (generator (2 , tt))) ⊕ ((sq 4 (sq 2 (generator (1 , tt)))) ⊕ ((sq 8 (generator (0 , tt))) ⊕ (sq 6 (sq 2 (generator (0 , tt))))))))
  S₁₀ : E.Term 28
  S₁₀ = ((sq 4 (generator (3 , tt))) ⊕ ((sq 7 (generator (1 , tt))) ⊕ (sq 6 (sq 3 (generator (0 , tt))))))
  S₁₁ : E.Term 29
  S₁₁ = ((sq 3 (generator (4 , tt))) ⊕ ((sq 5 (sq 2 (generator (2 , tt)))) ⊕ ((sq 8 (generator (1 , tt))) ⊕ ((sq 6 (sq 2 (generator (1 , tt)))) ⊕ (sq 7 (sq 3 (generator (0 , tt))))))))
open ERows public

r : Fin 8 → ℕ
r (0 , _) = 20
r (1 , _) = 22
r (2 , _) = 23
r (3 , _) = 25
r (4 , _) = 26
r (5 , _) = 27
r (6 , _) = 28
r (suc (suc (suc (suc (suc (suc (suc (_))))))) , _) = 29
module R = Layer r
module RRows where
  open R using (generator) renaming (sum to _⊕_; square to sq)
  T₃ : R.Term 21
  T₃ = (sq 1 (generator (0 , tt)))
  T₅ : R.Term 23
  T₅ = (sq 1 (generator (1 , tt)))
  T₈ : R.Term 26
  T₈ = ((sq 1 (generator (3 , tt))) ⊕ ((sq 2 (sq 1 (generator (2 , tt)))) ⊕ ((sq 4 (generator (1 , tt))) ⊕ (sq 6 (generator (0 , tt))))))
  T₁₁ : R.Term 29
  T₁₁ = ((sq 1 (generator (6 , tt))) ⊕ ((sq 2 (sq 1 (generator (4 , tt)))) ⊕ ((sq 4 (generator (3 , tt))) ⊕ ((sq 6 (generator (2 , tt))) ⊕ (sq 7 (generator (1 , tt)))))))
  T₁₄ : R.Term 32
  T₁₄ = ((sq 3 (generator (7 , tt))) ⊕ ((sq 4 (generator (6 , tt))) ⊕ ((sq 5 (generator (5 , tt))) ⊕ ((sq 6 (generator (4 , tt))) ⊕ ((sq 7 (generator (3 , tt))) ⊕ ((sq 9 (generator (2 , tt))) ⊕ ((sq 7 (sq 3 (generator (1 , tt)))) ⊕ ((sq 12 (generator (0 , tt))) ⊕ ((sq 9 (sq 3 (generator (0 , tt)))) ⊕ (sq 8 (sq 4 (generator (0 , tt)))))))))))))
open RRows public

module PCheck where
  open P using (generator) renaming (sum to _⊕_; square to sq)
  S₂′ : P.Term 20
  S₂′ = (sq 1 e₁)
  abstract
    testS₂ : P.Good S₂′
    testS₂ (0 , _) = refl
    testS₂ (suc (_) , ())
    closesS₂ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₂′ ≡ 0ₕ∙ 20
    closesS₂ X = P.At.vanishes X S₂′ testS₂
  S₄′ : P.Term 22
  S₄′ = (sq 1 e₃)
  abstract
    testS₄ : P.Good S₄′
    testS₄ (0 , _) = refl
    testS₄ (suc (_) , ())
    closesS₄ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₄′ ≡ 0ₕ∙ 22
    closesS₄ X = P.At.vanishes X S₄′ testS₄
  S₅′ : P.Term 23
  S₅′ = ((sq 1 e₄) ⊕ ((sq 2 e₃) ⊕ (sq 4 e₁)))
  abstract
    testS₅ : P.Good S₅′
    testS₅ (0 , _) = refl
    testS₅ (suc (_) , ())
    closesS₅ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₅′ ≡ 0ₕ∙ 23
    closesS₅ X = P.At.vanishes X S₅′ testS₅
  S₇′ : P.Term 25
  S₇′ = ((sq 1 e₆) ⊕ (sq 4 e₃))
  abstract
    testS₇ : P.Good S₇′
    testS₇ (0 , _) = refl
    testS₇ (suc (_) , ())
    closesS₇ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₇′ ≡ 0ₕ∙ 25
    closesS₇ X = P.At.vanishes X S₇′ testS₇
  S₈′ : P.Term 26
  S₈′ = ((sq 2 e₆) ⊕ ((sq 4 e₄) ⊕ (sq 7 e₁)))
  abstract
    testS₈ : P.Good S₈′
    testS₈ (0 , _) = refl
    testS₈ (suc (_) , ())
    closesS₈ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₈′ ≡ 0ₕ∙ 26
    closesS₈ X = P.At.vanishes X S₈′ testS₈
  S₉′ : P.Term 27
  S₉′ = ((sq 1 e₈) ⊕ ((sq 5 e₄) ⊕ ((sq 4 (sq 2 e₃)) ⊕ ((sq 8 e₁) ⊕ (sq 6 (sq 2 e₁))))))
  abstract
    testS₉ : P.Good S₉′
    testS₉ (0 , _) = refl
    testS₉ (suc (_) , ())
    closesS₉ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₉′ ≡ 0ₕ∙ 27
    closesS₉ X = P.At.vanishes X S₉′ testS₉
  S₁₀′ : P.Term 28
  S₁₀′ = ((sq 4 e₆) ⊕ ((sq 7 e₃) ⊕ (sq 6 (sq 3 e₁))))
  abstract
    testS₁₀ : P.Good S₁₀′
    testS₁₀ (0 , _) = refl
    testS₁₀ (suc (_) , ())
    closesS₁₀ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₁₀′ ≡ 0ₕ∙ 28
    closesS₁₀ X = P.At.vanishes X S₁₀′ testS₁₀
  S₁₁′ : P.Term 29
  S₁₁′ = ((sq 3 e₈) ⊕ ((sq 5 (sq 2 e₄)) ⊕ ((sq 8 e₃) ⊕ ((sq 6 (sq 2 e₃)) ⊕ (sq 7 (sq 3 e₁))))))
  abstract
    testS₁₁ : P.Good S₁₁′
    testS₁₁ (0 , _) = refl
    testS₁₁ (suc (_) , ())
    closesS₁₁ : (X : Pointed₀) (g : P.Generators (CohomologySquares X)) →
      P.evaluate (CohomologySquares X) g S₁₁′ ≡ 0ₕ∙ 29
    closesS₁₁ X = P.At.vanishes X S₁₁′ testS₁₁
open PCheck public

module ECheck where
  open E using (generator) renaming (sum to _⊕_; square to sq)
  T₃′ : E.Term 21
  T₃′ = (sq 1 S₂)
  abstract
    testT₃ : E.Good T₃′
    testT₃ (0 , _) = refl
    testT₃ (1 , _) = refl
    testT₃ (2 , _) = refl
    testT₃ (3 , _) = refl
    testT₃ (4 , _) = refl
    testT₃ (suc (suc (suc (suc (suc (_))))) , ())
    closesT₃ : (X : Pointed₀) (g : E.Generators (CohomologySquares X)) →
      E.evaluate (CohomologySquares X) g T₃′ ≡ 0ₕ∙ 21
    closesT₃ X = E.At.vanishes X T₃′ testT₃
  T₅′ : E.Term 23
  T₅′ = (sq 1 S₄)
  abstract
    testT₅ : E.Good T₅′
    testT₅ (0 , _) = refl
    testT₅ (1 , _) = refl
    testT₅ (2 , _) = refl
    testT₅ (3 , _) = refl
    testT₅ (4 , _) = refl
    testT₅ (suc (suc (suc (suc (suc (_))))) , ())
    closesT₅ : (X : Pointed₀) (g : E.Generators (CohomologySquares X)) →
      E.evaluate (CohomologySquares X) g T₅′ ≡ 0ₕ∙ 23
    closesT₅ X = E.At.vanishes X T₅′ testT₅
  T₈′ : E.Term 26
  T₈′ = ((sq 1 S₇) ⊕ ((sq 2 (sq 1 S₅)) ⊕ ((sq 4 S₄) ⊕ (sq 6 S₂))))
  abstract
    testT₈ : E.Good T₈′
    testT₈ (0 , _) = refl
    testT₈ (1 , _) = refl
    testT₈ (2 , _) = refl
    testT₈ (3 , _) = refl
    testT₈ (4 , _) = refl
    testT₈ (suc (suc (suc (suc (suc (_))))) , ())
    closesT₈ : (X : Pointed₀) (g : E.Generators (CohomologySquares X)) →
      E.evaluate (CohomologySquares X) g T₈′ ≡ 0ₕ∙ 26
    closesT₈ X = E.At.vanishes X T₈′ testT₈
  T₁₁′ : E.Term 29
  T₁₁′ = ((sq 1 S₁₀) ⊕ ((sq 2 (sq 1 S₈)) ⊕ ((sq 4 S₇) ⊕ ((sq 6 S₅) ⊕ (sq 7 S₄)))))
  abstract
    testT₁₁ : E.Good T₁₁′
    testT₁₁ (0 , _) = refl
    testT₁₁ (1 , _) = refl
    testT₁₁ (2 , _) = refl
    testT₁₁ (3 , _) = refl
    testT₁₁ (4 , _) = refl
    testT₁₁ (suc (suc (suc (suc (suc (_))))) , ())
    closesT₁₁ : (X : Pointed₀) (g : E.Generators (CohomologySquares X)) →
      E.evaluate (CohomologySquares X) g T₁₁′ ≡ 0ₕ∙ 29
    closesT₁₁ X = E.At.vanishes X T₁₁′ testT₁₁
  T₁₄′ : E.Term 32
  T₁₄′ = ((sq 3 S₁₁) ⊕ ((sq 4 S₁₀) ⊕ ((sq 5 S₉) ⊕ ((sq 6 S₈) ⊕ ((sq 7 S₇) ⊕ ((sq 9 S₅) ⊕ ((sq 7 (sq 3 S₄)) ⊕ ((sq 12 S₂) ⊕ ((sq 9 (sq 3 S₂)) ⊕ (sq 8 (sq 4 S₂)))))))))))
  abstract
    testT₁₄ : E.Good T₁₄′
    testT₁₄ (0 , _) = refl
    testT₁₄ (1 , _) = refl
    testT₁₄ (2 , _) = refl
    testT₁₄ (3 , _) = refl
    testT₁₄ (4 , _) = refl
    testT₁₄ (suc (suc (suc (suc (suc (_))))) , ())
    closesT₁₄ : (X : Pointed₀) (g : E.Generators (CohomologySquares X)) →
      E.evaluate (CohomologySquares X) g T₁₄′ ≡ 0ₕ∙ 32
    closesT₁₄ X = E.At.vanishes X T₁₄′ testT₁₄
open ECheck public

module RCheck where
  open R using (generator) renaming (sum to _⊕_; square to sq)
  U₁₈′ : R.Term 36
  U₁₈′ = ((sq 3 (sq 1 T₁₄)) ⊕ ((sq 7 T₁₁) ⊕ ((sq 4 (sq 2 (sq 1 T₁₁))) ⊕ ((sq 10 T₈) ⊕ ((sq 8 (sq 2 T₈)) ⊕ ((sq 13 T₅) ⊕ ((sq 9 (sq 4 T₅)) ⊕ ((sq 15 T₃) ⊕ ((sq 13 (sq 2 T₃)) ⊕ ((sq 12 (sq 3 T₃)) ⊕ (sq 11 (sq 4 T₃))))))))))))
  abstract
    testU₁₈ : R.Good U₁₈′
    testU₁₈ (0 , _) = refl
    testU₁₈ (1 , _) = refl
    testU₁₈ (2 , _) = refl
    testU₁₈ (3 , _) = refl
    testU₁₈ (4 , _) = refl
    testU₁₈ (5 , _) = refl
    testU₁₈ (6 , _) = refl
    testU₁₈ (7 , _) = refl
    testU₁₈ (suc (suc (suc (suc (suc (suc (suc (suc (_)))))))) , ())
    closesU₁₈ : (X : Pointed₀) (g : R.Generators (CohomologySquares X)) →
      R.evaluate (CohomologySquares X) g U₁₈′ ≡ 0ₕ∙ 36
    closesU₁₈ X = R.At.vanishes X U₁₈′ testU₁₈
open RCheck public
