{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupKunnethGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (ℕ; module PlusBis)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteTruncProduct as Choices
import HopfInvariantOne.Geometry.FiniteExternalCupAdditivity as Add
import HopfInvariantOne.Geometry.FiniteExternalCupKunneth as K

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i PlusBis.+' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) (A : Type₀) where
  module Map = K.At Y R d n p q degree basis using (module Cup; module Over)
  module H = Map.Over A using (coefficients; tuple; tensors; external; represents; comparison)
  module Fm = Add.At Y R d n p q degree basis using (additive)
  G = Ring→AbGroup R
  Source = ΠAbGroup {X = F.Fin n} (λ i → coHomGr (p i) G A)
  Target = coHomGr d G (A × Y)
  private
    module S = AbGroupStr (Source .snd)
    module T = AbGroupStr (Target .snd)
    Eq : Source .fst → Source .fst → Type₀
    Eq x y = H.external (x S.+ y) ≡ H.external x T.+ H.external y
    chosen = Choices.coordinates n H.tuple
    proof : (x y : ST.∥ ((i : F.Fin n) → H.tuple i) ∥₂) → Eq (Iso.fun chosen x) (Iso.fun chosen y)
    proof = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
      H.represents (λ i x → f i x +ₖ g i x)
      ∙ cong ST.∣_∣₂ (funExt λ xy → funExt⁻ (Fm.additive (λ i → f i (xy .fst)) (λ i → g i (xy .fst))) (xy .snd))
      ∙ sym (cong₂ T._+_ (H.represents f) (H.represents g))
    additive : (x y : Source .fst) → Eq x y
    additive x y = transport (λ j → Eq (Iso.sec chosen x j) (Iso.sec chosen y j)) (proof (Iso.inv chosen x) (Iso.inv chosen y))
  external : AbGroupHom Source Target
  external = H.external , makeIsGroupHom additive
  comparison : isEquiv (Map.Cup.Φ .fst) → AbGroupEquiv Source Target
  comparison verified = H.comparison verified , external .snd
