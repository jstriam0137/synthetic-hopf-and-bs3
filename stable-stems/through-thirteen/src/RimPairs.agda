{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairs where

-- The cross term of the product is the second spherical quotient.
-- Doubling that term brings it back to the suspended wedge.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.NineRunExcision using (up; compose; c-up; cf-up)
open import StemSeven.CircleExponents using (Exponent)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import ThreeByThree using (Period)

open import Cubical.HITs.Sn.Degree using (degree)
open import SuspendedClasses using (pointed)
open import QuaternionicAxes using (B; X; b; d; u; other; unit; y-connected; u-connected)
open import RimLines using (axes; connected)
open import RimSmash using (U; incl; s; shift)
open import RimAxes using (Σ₈; lift₈; V; scale)
import RimLines
import RimSmash
import RimAxes
import QuaternionicDegree
import RimDegree
import SphericalQuotient

private
  f = fst b ∘ axes
  H = π'∘∙Hom 16 (lift₈ f)
  L = π'∘∙Hom 16 (lift₈ incl)
  R = π'∘∙Hom 16 s
  D = π'∘∙Hom 16 (lift₈ (fst d))
  post = π'∘∙Hom 16 (lift₈ (fst b))
  inc = π'∘∙Hom 16 (lift₈ axes)

  abstract
    ca : isConnected 12 (typ (Σ₈ (typ B)))
    ca = c-up 8 4 (connectedFunPresConnected 4 {f = fst u}
      (isConnectedPath 4 (sphereConnected 4) _ _) (isConnectedFunSubtr 4 5 _ u-connected))

    high : isConnectedFun 8 (up 8 incl)
    high = cf-up 8 0 incl (λ _ → isConnectedZero _)

    left : (x : π' 17 (Σ₈ (typ B))) → fst H (fst L x) ≡ fst D x
    left = S.elim (λ _ → S.isSetPathImplicit) λ z →
      pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
        (cong (_∘ fst z) (sym (compose 8 f incl)))

    triangle : (x : π' 17 (Σ₈ U)) → fst post (fst inc x) ≡ fst H x
    triangle = S.elim (λ _ → S.isSetPathImplicit) λ z →
      pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
        (cong (_∘ fst z) (sym (compose 8 (fst b) axes)))

  module Split = SphericalQuotient.At 16 (lift₈ incl) ca high RimSmash.sphere
    RimSmash.p north RimSmash.null s RimSmash.sec

  module At (six : Exponent 2 (π'Gr 16 (S₊∙ 11))) (ρ : S₊ 6 → S₊ 6) (weight : degree 6 ρ ≡ pos 2)
      (l : S₊ 6 → S₊ 3) (mixed : U → typ B)
      (right : (y : S₊ 6) → fst b (fst other (ρ y)) ≡ fst b (sym (fst unit (l y))))
      (both : (x : S₊ 3) (y : S₊ 6) → f (x , ρ y) ≡ fst d (mixed (x , y))) where
    module Axis = RimAxes.With six ρ weight l right
    m = π'∘∙Hom 16 (lift₈ mixed)
    double : GroupHom (π'Gr 16 (S₊∙ 17)) (π'Gr 16 (S₊∙ 17))
    double = π'∘∙Hom 16 (up 11 ρ , refl)

    abstract
      same : (x : π' 17 (S₊∙ 17)) → fst H (fst R (fst double x)) ≡ fst D (fst m (fst R x))
      same = S.elim (λ _ → S.isSetPathImplicit) λ z →
        pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
          (cong (_∘ fst z) (cong (up 8 f ∘_) (RimSmash.move ρ)
            ∙ cong (_∘ fst s) (sym (compose 8 f (shift ρ))
              ∙ cong (up 8) (funExt λ (v : U) → both (fst v) (snd v)) ∙ compose 8 (fst d) mixed)))

      first : (x : π' 17 (Σ₈ (typ B))) → Period 8 V (fst H (fst L x))
      first x = multiply V (fst H (fst L x)) 2 4 ∙ cong (pos 2 ℤ[ V ]·_)
        (cong (pos 4 ℤ[ V ]·_) (left x) ∙ Axis.bound x) ∙ rUnitℤ· V (pos 2)

      second : (x : π' 17 (S₊∙ 17)) → Period 8 V (fst H (fst R x))
      second x = multiply V (fst H (fst R x)) 4 2 ∙ cong (pos 4 ℤ[ V ]·_)
        (sym (homPresℤ· (compGroupHom R H) x (pos 2))
         ∙ cong (fst (compGroupHom R H)) (sym (RimDegree.seventeen ρ weight x))
         ∙ same x) ∙ Axis.bound (fst m (fst R x))

      product : (x : π' 17 (Σ₈ U)) → Period 8 V (fst H x)
      product = Split.kill (compGroupHom H (scale 8)) first second

  abstract
    on-product : Exponent 2 (π'Gr 16 (S₊∙ 11)) → (x : π' 17 (Σ₈ U)) → Period 8 V (fst H x)
    on-product six x = RimLines.Using.apply {P = Period 8 V (fst H x)} (S.squash₂ _ _)
      (λ ρ w l m a t → At.product six ρ w l m a t x) QuaternionicDegree.degree-two

abstract
  bound : Exponent 2 (π'Gr 16 (S₊∙ 11)) → (x : π' 17 (Σ₈ (typ X))) → Period 8 V (fst post x)
  bound six x = T.rec (S.squash₂ _ _) (λ { (v , t) →
    cong (pos 8 ℤ[ V ]·_) (cong (fst post) (sym t) ∙ triangle v) ∙ on-product six v })
    (post-surjective 16 (lift₈ axes) (cf-up 8 10 axes connected) x)
