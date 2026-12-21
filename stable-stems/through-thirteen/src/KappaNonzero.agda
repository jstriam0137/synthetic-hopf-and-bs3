{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaNonzero where

-- The fourfold shuffle cannot contain zero or any double.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import Cubical.HITs.PropositionalTruncation as T
open import KappaMark using (κ₂; project; detects)
open import KappaOrbit using (G)
open import KappaConstruction using (Kappa)
open import Cubical.Foundations.Pointed using (const∙)
open import EpsilonBracket using (Representative; module On)
import KappaExtension
import KappaGeometry
import KappaObstruction
import SigmaResidue

abstract
  obstruction : KappaObstruction.Test
  obstruction = KappaGeometry.Test.impossible

  nonzero : ¬ (κ₂ ≡ SigmaResidue.zero)
  nonzero = KappaObstruction.close obstruction

  excludes-zero : ¬ Kappa (GroupStr.1g (snd G))
  excludes-zero m = nonzero (transport (sym SigmaResidue.bracket-zero) m)

  no-half : (x : fst G) → Kappa x → (v : fst G) → ¬ (pos 2 ℤ[ G ]· v ≡ x)
  no-half x m v p = nonzero (sym (transport (detects x) m)
    ∙ sym (transport (sym (SigmaResidue.divisible x)) T.∣ v , p ∣₁))

-- The conclusion applies to each compatible system of nullhomotopies.
module For (w : Representative) where
  private module F = On.Four w

  abstract
    no-extension : (p : F.Outer.LeftNull) (q : F.Outer.RightNull) (r : F.Inner.RightNull)
      (s : F.Outer.representative p q ≡ const∙ _ _) (t : F.Inner.representative q r ≡ const∙ _ _) →
      ¬ KappaExtension.For.At.Extends w p q r s t
    no-extension p q r s t ext =
      nonzero (transport (sym (KappaExtension.For.At.criterion w p q r s t)) ext)
