{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.CircleTruncation where

-- The actual suspension meridian identifies a circle with the path
-- space between the poles of the 2-truncated suspension.  The standard
-- circle calculation is Cubical's native integral EM encode/decode.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.Path
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ; isOfHLevelTrunc)
open import Cubical.HITs.S1 using (S¹; base; isGroupoidS¹)
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected
import Cubical.ZCohomology.Properties as Integral

CircleModel : Type₀ → Type₀
CircleModel C = PT.∥ C ≃ S¹ ∥₁

Coefficient : Type₀ → Type₀
Coefficient C = ∥ Susp C ∥ 4

coefficient-point : (C : Type₀) → Coefficient C
coefficient-point C = ∣ north ∣ₕ

meridian : (C : Type₀) → C → Path (Coefficient C) ∣ north ∣ₕ ∣ south ∣ₕ
meridian C x = cong ∣_∣ₕ (merid x)

private
  standard-unit-equiv : S¹ ≃ Path (Coefficient S¹) ∣ north ∣ₕ ∣ north ∣ₕ
  standard-unit-equiv = compEquiv
    (invEquiv (Trunc.truncIdempotent≃ 3 isGroupoidS¹))
    (isoToEquiv (Integral.Iso-Kn-ΩKn+1 1))

  standard-unit-readback : (x : S¹)
    → standard-unit-equiv .fst x ≡ meridian S¹ x ∙ sym (meridian S¹ base)
  standard-unit-readback x = congFunct ∣_∣ₕ (merid x) (sym (merid base))

  standard-meridian-is-equiv : isEquiv (meridian S¹)
  standard-meridian-is-equiv = lCancelIsEquiv (_∙ sym (meridian S¹ base))
    (meridian S¹)
    (subst isEquiv (funExt standard-unit-readback) (standard-unit-equiv .snd))
    (compPathrEquiv (sym (meridian S¹ base)) .snd)

meridian-is-equiv : (C : Type₀) → CircleModel C → isEquiv (meridian C)
meridian-is-equiv C = PT.rec (isPropIsEquiv (meridian C))
  (EquivJ (λ C _ → isEquiv (meridian C)) standard-meridian-is-equiv)

equator-at-poles : (C : Type₀) → CircleModel C
  → C ≃ Path (Coefficient C) ∣ north ∣ₕ ∣ south ∣ₕ
equator-at-poles C circle = meridian C , meridian-is-equiv C circle

suspension-unit : (C : Pointed₀) → C .fst
  → Path (Coefficient (C .fst)) ∣ north ∣ₕ ∣ north ∣ₕ
suspension-unit C x = meridian (C .fst) x ∙ sym (meridian (C .fst) (C .snd))

circle-unit : (C : Pointed₀) → CircleModel (C .fst)
  → C ≃∙ (Path (Coefficient (C .fst)) ∣ north ∣ₕ ∣ north ∣ₕ , refl)
circle-unit C circle = compEquiv (equator-at-poles (C .fst) circle)
  (compPathrEquiv (sym (meridian (C .fst) (C .snd)))) , rCancel _

circle-connected : (C : Type₀) → CircleModel C → isConnected 2 C
circle-connected C = PT.rec isPropIsContr
  (λ e → isConnectedRetractFromIso 2 (equivToIso e) (sphereConnected 1))

suspension-connected : (C : Type₀) → CircleModel C → isConnected 3 (Susp C)
suspension-connected C = PT.rec isPropIsContr
  (λ e → isConnectedRetractFromIso 3 (IsoType→IsoSusp (equivToIso e)) (sphereConnected 2))

coefficient-connected : (C : Type₀) → CircleModel C → isConnected 3 (Coefficient C)
coefficient-connected C circle = isOfHLevelRespectEquiv 0 (Trunc.truncOfTruncEq 3 1)
  (suspension-connected C circle)

meridian-natural : {C D : Type₀} (f : C → D) (x : C)
  → cong (Trunc.map (suspFun f)) (meridian C x) ≡ meridian D (f x)
meridian-natural f x = refl

pointed-maps-set : {ℓ ℓ' : Level} (X : Pointed ℓ) (Y : Pointed ℓ')
  → isConnected 3 (X .fst) → isOfHLevel 4 (Y .fst) → isSet (X →∙ Y)
pointed-maps-set X Y connected truncated = isOfHLevelRetract 2
  (λ { (f , p) → f , funExt (λ (_ : Unit) → p) })
  (λ { (f , p) → f , cong (λ g → g tt) p })
  (λ _ → refl)
  (isOfHLevelPrecomposeConnected 2 2 (λ _ → Y .fst , truncated)
    (λ (_ : Unit) → X .snd) (isConnectedPoint 2 connected (X .snd)) (λ _ → Y .snd))

pointed-equivalences-set : {ℓ ℓ' : Level} (X : Pointed ℓ) (Y : Pointed ℓ')
  → isConnected 3 (X .fst) → isOfHLevel 4 (Y .fst) → isSet (X ≃∙ Y)
pointed-equivalences-set X Y connected truncated = isOfHLevelRetract 2
  (λ { ((f , e) , p) → (f , p) , e })
  (λ { ((f , p) , e) → (f , e) , p })
  (λ _ → refl)
  (isSetΣ (pointed-maps-set X Y connected truncated)
    (λ f → isProp→isSet (isPropIsEquiv (f .fst))))
