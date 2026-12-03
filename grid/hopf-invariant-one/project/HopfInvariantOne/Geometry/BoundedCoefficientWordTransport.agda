{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedCoefficientWordTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Word
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op

module Into (w : ℕ) (V : ℕ → AbGroup ℓ-zero)
  (act : (g e : ℕ) → g + e ≤ w → Op.At.Free e .fst → AbGroupHom (V g) (V (g + e))) where
  module At (g : ℕ) (v : W.Word) (ad : W.Admissible v) (x : V g .fst) where
    private r = W.degree v
    compare : (e : ℕ) (q : r ≡ e) (p : g + r ≡ g + e) (b : g + r ≤ w) (c : g + e ≤ w) →
      subst (λ u → V u .fst) p (act g r b (Word.word r (v , ad , refl)) .fst x)
      ≡ act g e c (Word.word e (v , ad , q)) .fst x
    compare e q = J (λ e q → (p : g + r ≡ g + e) (b : g + r ≤ w) (c : g + e ≤ w) →
      subst (λ u → V u .fst) p (act g r b (Word.word r (v , ad , refl)) .fst x)
      ≡ act g e c (Word.word e (v , ad , q)) .fst x)
      (λ p b c → cong (λ u → subst (λ d → V d .fst) u (act g r b (Word.word r (v , ad , refl)) .fst x)) (isSetℕ _ _ p refl)
        ∙ substRefl {B = λ u → V u .fst} _ ∙ cong (λ l → act g r l (Word.word r (v , ad , refl)) .fst x) (isProp≤ b c)) q
