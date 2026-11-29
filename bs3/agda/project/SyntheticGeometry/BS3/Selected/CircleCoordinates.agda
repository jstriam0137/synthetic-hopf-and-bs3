{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CircleCoordinates where

-- Every pointed circle equivalence to a loop space preserves the
-- selected circle operation.  Wedge connectivity supplies the whole
-- two-variable path, including its unit-corner coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.WedgeConnectivity
import Cubical.HITs.S1 as S1
import Cubical.HITs.Sn.Properties as Sn
open import SyntheticGeometry.BS3.Selected.Circle

private
  variable ℓ : Level
  unit-square : {A : Type ℓ} {a : A} {t : a ≡ a} (p : t ≡ refl)
    → rUnit t ∙ cong (t ∙_) (sym p) ≡ lUnit t ∙ cong (_∙ t) (sym p)
  unit-square {a = a} p = J (λ t q → rUnit t ∙ cong (t ∙_) q ≡ lUnit t ∙ cong (_∙ t) q)
    refl (sym p)

module Coordinates {ℓ : Level} (Y : Pointed ℓ) (e : (C , C-point) ≃∙ Ω Y) where
  private
    f : S1.S¹ → typ (Ω Y)
    f x = e .fst .fst (decode x)
    point : f S1.base ≡ refl
    point = e .snd
    groupoid : isGroupoid (typ (Ω Y))
    groupoid = isOfHLevelRespectEquiv 3 (e .fst) C-groupoid
    right : (x : S1.S¹) → f (x S1.· S1.base) ≡ f x ∙ f S1.base
    right x = cong f (Sn.rUnitS¹ x) ∙ rUnit (f x) ∙ cong (f x ∙_) (sym point)
    left : (x : S1.S¹) → f (S1.base S1.· x) ≡ f S1.base ∙ f x
    left x = lUnit (f x) ∙ cong (_∙ f x) (sym point)
    corner : right S1.base ≡ left S1.base
    corner = sym (lUnit (rUnit (f S1.base) ∙ cong (f S1.base ∙_) (sym point)))
      ∙ unit-square point
    module W = WedgeConnectivity 1 1 (S1.S¹ , S1.base) (Sn.sphereConnected 1)
      (S1.S¹ , S1.base) (Sn.sphereConnected 1)
      (λ a b → (f (a S1.· b) ≡ f a ∙ f b) , groupoid _ _) right left corner
      using (extension)

  product : (a b : C) → e .fst .fst (multiply a b) ≡ e .fst .fst a ∙ e .fst .fst b
  product a b = W.extension (encode a) (encode b)
    ∙ cong₂ _∙_ (cong (e .fst .fst) (Iso.ret circle-iso a))
      (cong (e .fst .fst) (Iso.ret circle-iso b))
