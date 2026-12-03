{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FilteredCochainSquareComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.FiniteFilteredCochainElimination as Elimination

module At (G : ℕ → AbGroup ℓ-zero)
  (d : ∀ j → AbGroupHom (G j) (G j))
  (b : ∀ j → AbGroupHom (G j) (G (suc j)))
  (twice : ∀ j x → AbGroupStr._+_ (G j .snd) x x ≡ AbGroupStr.0g (G j .snd)) where
  open Elimination.At G d b
  concentrated : ∀ j → E j → Row j 3
  concentrated j x = x , Gp.0g (suc j) , Gp.0g (suc (suc j)) , tt
  differential : ∀ j → Row j 3 → Row j 3
  differential j = total j 3 (Gp.0g j)
  SlicesSquareZero = (j : ℕ) (x : E j) → differential j (differential j (concentrated j x)) ≡ zeros j 3

  module FromSquare (square : SlicesSquareZero) where
    private
      computes : ∀ j x → differential j (concentrated j x) ≡ (D j x , B j x , Gp.0g (suc (suc j)) , tt)
      computes j x = ΣPathP (Gp.+IdL j (D j x) , ΣPathP
        (cong (Gp._+_ (suc j) (B j x)) (IsGroupHom.pres1 (d (suc j) .snd)) ∙ Gp.+IdR (suc j) (B j x)
        , ΣPathP (cong₂ (Gp._+_ (suc (suc j))) (IsGroupHom.pres1 (b (suc j) .snd))
          (IsGroupHom.pres1 (d (suc (suc j)) .snd)) ∙ Gp.+IdL (suc (suc j)) _ , refl)))
      second : ∀ j x → Gp._+_ (suc j) (B j (D j x)) (D (suc j) (B j x)) ≡ Gp.0g (suc j)
      second j x = sym (cong (λ t → differential j t .snd .fst) (computes j x))
        ∙ cong (λ t → t .snd .fst) (square j x)

    mixed : ∀ j x → D (suc j) (B j x) ≡ B j (D j x)
    mixed j x = sym (Gp.+IdL k y) ∙ cong (λ t → Gp._+_ k t y) (sym (twice k w))
      ∙ sym (Gp.+Assoc k w w y) ∙ cong (Gp._+_ k w) (second j x) ∙ Gp.+IdR k w
      where
      k = suc j
      y = D k (B j x)
      w = B j (D j x)
    reduced-square : ∀ j x → B (suc j) (B j x) ≡ Gp.0g (suc (suc j))
    reduced-square j x = sym (Gp.+IdR k v)
      ∙ cong (Gp._+_ k v) (sym (IsGroupHom.pres1 (d k .snd)))
      ∙ sym (cong (λ t → differential j t .snd .snd .fst) (computes j x))
      ∙ cong (λ t → t .snd .snd .fst) (square j x)
      where
      k = suc (suc j)
      v = B (suc j) (B j x)
