{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.LowerGeometry.RetractionExtension where

-- A retraction on the actual fundamental groups supplies the complete
-- extension theorem for all two-type targets once the source two-type
-- truncation is a groupoid.  The map and its restriction homotopy are
-- constructed from native character realization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base using (πGr; πFun; πHom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import SyntheticGeometry.Cellular.LowerOrbit.CharacterRealization as R
open import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout using (pi-comp)
open import SyntheticGeometry.Cellular.LowerOrbit.DiagonalExtension using (DiagonalExtension)

strict-pi : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) (x : X)
  → (g : πGr 0 (X , x) .fst)
  → πFun 0 (f , refl) g ≡ ST.map (cong f) g
strict-pi f x = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ p → cong ST.∣_∣₂ (λ i → doubleCompPath-filler refl (cong f p) refl (~ i)))

module Retract {ℓX ℓY : Level} (X : Pointed ℓX) (Y : Pointed ℓY)
  (v : X →∙ Y) (connected-X : isConnected 2 (typ X))
  (connected-Y : isConnected 2 (typ Y))
  (back : GroupHom (πGr 0 Y) (πGr 0 X))
  (right : (g : πGr 0 X .fst) → back .fst (πFun 0 v g) ≡ g)
  (two-type-is-groupoid : isGroupoid (Tr.∥ typ X ∥ 4)) where

  X₁ : Pointed ℓX
  X₁ = Tr.hLevelTrunc∙ 3 X

  unit : X →∙ X₁
  unit = Tr.∣_∣ , refl

  embedding : GroupHom (πGr 0 X) (πGr 0 X₁)
  embedding = compGroupHom (GroupIso→GroupHom (R.truncation-loop-iso X))
    (GroupIso→GroupHom (R.raw-iso X₁ (Tr.isOfHLevelTrunc 3)))

  embedding-readback : (g : πGr 0 X .fst) → embedding .fst g ≡ πFun 0 unit g
  embedding-readback = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ p → sym (strict-pi Tr.∣_∣ (pt X) ST.∣ p ∣₂))

  realized : Σ[ f ∈ (Y →∙ X₁) ]
    ((g : πGr 0 Y .fst) → πFun 0 f g ≡ embedding .fst (back .fst g))
  realized = R.realize Y X₁ connected-Y (Tr.isOfHLevelTrunc 3)
    (compGroupHom back embedding)

  commutes : (x : typ X) → realized .fst .fst (v .fst x) ≡ Tr.∣ x ∣
  commutes = R.equal-maps connected-X (Tr.isOfHLevelTrunc 3)
    (realized .fst ∘∙ v) unit
    (λ g → pi-comp v (realized .fst) g
      ∙ realized .snd (πFun 0 v g)
      ∙ cong (embedding .fst) (right g) ∙ embedding-readback g)

  raise : typ X₁ → Tr.∥ typ X ∥ 4
  raise = Tr.rec two-type-is-groupoid Tr.∣_∣

  extension : {ℓZ : Level} → DiagonalExtension ℓZ (v .fst)
  extension Z level-Z f = PT.∣
    (λ y → Tr.rec level-Z f (raise (realized .fst .fst y))) ,
    (λ x → cong (λ z → Tr.rec level-Z f (raise z)) (commutes x)) ∣₁
