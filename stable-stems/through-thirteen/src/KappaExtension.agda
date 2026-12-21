{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaExtension where

-- Zero in the residue group means precisely that ε extends over
-- the four-cell complex for any fixed compatible defining system.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (const∙)
open import Cubical.Foundations.Univalence using (hPropExt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fifth-stem)
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonNu using (ν₂₆)
open import EpsilonBracket using (Representative; module On)
open import KappaConstruction using (Member; at)
open import KappaMark using (κ₂)
open import KappaProductsExact using (eta-onto; epsilon-zero)
import TwelfthStable
import SigmaResidue
import FourfoldComparison
import FourfoldExtension

private
  abstract
    base : (κ₂ ≡ SigmaResidue.zero) ≡ Member (1π' 32)
    base = SigmaResidue.bracket-zero ∙ cong Member (IsGroupHom.pres1 (snd (Stem.stabilize 14 2)))

module For (w : Representative) where
  module F = On.Four w
  module J = FourfoldComparison.For {U = S₊∙ 29} (raise 17 9 8 (fst w)) ν₂₆ (η 26) (degree 29 2)
  module V = J.Exact (TwelfthStable.stable 4) (fifth-stem 19) (λ v → eta-onto S.∣ v ∣₂) (epsilon-zero w)
  module At (p : F.Outer.LeftNull) (q : F.Outer.RightNull) (r : F.Inner.RightNull)
    (s : F.Outer.representative p q ≡ const∙ _ _) (t : F.Inner.representative q r ≡ const∙ _ _) where
    module A = FourfoldExtension.For.At (raise 17 9 8 (fst w)) ν₂₆ (η 26) (degree 29 2) p q r s t
    open A public using (Complex; bottom; Extends)
    private
      abstract
        member : Member (1π' 32) ≡ A.HitsZero
        member = hPropExt T.squash₁ T.squash₁
          (λ m → V.complete (p , q , r , s , t) (1π' 32) (at w (1π' 32) m))
          (λ hit → T.∣ w , T.map (λ { (v , z) → (p , q , r , v , t) , z }) hit ∣₁)
    abstract
      criterion : (κ₂ ≡ SigmaResidue.zero) ≡ Extends
      criterion = base ∙ member ∙ A.Test.criterion (TwelfthStable.stable 4) (epsilon-zero w)
