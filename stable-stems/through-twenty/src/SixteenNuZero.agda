{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenNuZero where

-- Multiplication by ν kills the sixteenth stem. The first
-- generator shuffles across a bracket to the twelfth stem.
-- The second is a right multiple of η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import HopfWitnesses using (σ₄₆; σ₅₃; η₆₀; η₆₁; ν₆₁)
open import BarSigmaOrder using (X; Y; pre; InBracket; product)
open import SixteenMarked using (η*; filtration-seven)
import Cubical.Homotopy.Group.SuspensionMap
import SixteenMarked as Basis
import RhoEtaProduct
import NineSpectrumShuffle
import MooreEtaCone
import TwelfthStable
import VanishingClient
import CyclicAxes
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = GroupStr (snd X)
  module B = CyclicAxes.With 0 0 Basis.chart
  module R = B.Map pre
  module S = NineSpectrumShuffle.At σ₄₆ (σ₅₃ ∘∙ MooreEtaCone.two) η₆₀ ν₆₁

  abstract
    right : T.∥ S.R.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso
      (isContr→isProp (VanishingClient.fourth 54) ∣ η₆₀ ∘∙ ν₆₁ ∣₂ (1π' 64))

    early : isInKer pre η*
    early = S.on-classes (isConnectedSubtr 3 44 (sphereConnected 46)) η* (1π' 65)
      Basis.member right (λ q r → isContr→isProp (TwelfthStable.stable 39) _ _)
      ∙ cong A.inv (pres1 (snd (π'∘∙Hom 64 σ₄₆))) ∙ GroupTheory.inv1g X

    composite : (x : π' 61 (S₊∙ 46)) → isInKer pre (fst RhoEtaProduct.by-eta x)
    composite = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (∘∙-assoc u η₆₁ (Cubical.Homotopy.Group.SuspensionMap.suspMap 63 ν₆₁))
        ∙ cong (fst (π'∘∙Hom 64 u)) (isContr→isProp (VanishingClient.fourth 55)
          ∣ η₆₁ ∘∙ Cubical.Homotopy.Group.SuspensionMap.suspMap 63 ν₆₁ ∣₂ (1π' 65))
        ∙ pres1 (snd (π'∘∙Hom 64 u))

    late : isInKer pre filtration-seven
    late = T.rec (ST.squash₂ _ _) (λ { (v , e) → cong (fst pre) (sym e) ∙ composite v })
      RhoEtaProduct.product

abstract
  zero : (x : fst Y) → isInKer pre x
  zero x = R.second (cong (fst pre) Basis.first ∙ early) (cong (fst pre) Basis.second ∙ late) x
    ∙ rUnitℤ· X (pos (B.j x))

  period : (x : fst X) → InBracket x → x A.· x ≡ A.1g
  period x m = T.rec (ST.squash₂ _ _) (λ { (v , e) → sym e ∙ zero v }) (product x m)
