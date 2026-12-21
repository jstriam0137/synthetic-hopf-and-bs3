{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBinaryProduct where

-- The degree-two mixed identity contributes one further bit
-- modulo the wedge image. No choice of a wedge representative
-- in the image is required.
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
open import StemSeven.NineRunExcision using (up; compose; c-up; cf-up)
open import HopfKernel.AttachmentKernel using (post-surjective)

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


open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound
open import RimBinaryAxes using (Low)
import RimBinaryAxes
import BinarySummand

module With {G : Group₀} (c : Comm G) (g : GroupHom V G) (low : Low g) where
  module Z = BinarySummand.Sum c (compGroupHom H g) L R Split.kill
  first = compGroupHom (compGroupHom L H) g

  module At (ρ : S₊ 6 → S₊ 6) (weight : degree 6 ρ ≡ pos 2)
      (l : S₊ 6 → S₊ 3) (mixed : U → typ B)
      (right : (y : S₊ 6) → fst b (fst other (ρ y)) ≡ fst b (sym (fst unit (l y))))
      (both : (x : S₊ 3) (y : S₊ 6) → f (x , ρ y) ≡ fst d (mixed (x , y))) where
    module Axis = RimBinaryAxes.With c g low ρ weight l right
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

      small : ImageBound 2 (fst first)
      small = image-via (fst first) (fst g ∘ fst D)
        (λ x → T.∣ x , cong (fst g) (sym (left x)) ∣₁) Axis.bound

      second : (x : π' 17 (S₊∙ 17)) → isInIm first (pos 2 ℤ[ G ]· fst g (fst H (fst R x)))
      second x = T.∣ fst m (fst R x) , cong (fst g) (left _ ∙ sym (same x)
        ∙ cong (fst (compGroupHom R H)) (RimDegree.seventeen ρ weight x))
        ∙ homPresℤ· (compGroupHom (compGroupHom R H) g) x (pos 2) ∣₁

      product : ImageBound 4 (fst g ∘ fst H)
      product = Z.bound {m = 2} small S.∣ idfun∙ _ ∣₂ (λ x → let k , e = πₙ'Sⁿ-gen-by-idfun 16 x in k , sym e) (second _)

  abstract
    on-product : ImageBound 4 (fst g ∘ fst H)
    on-product = RimLines.Using.apply (isPropImageBound 4 (fst g ∘ fst H))
      At.product QuaternionicDegree.degree-two

    bound : ImageBound 4 (fst g ∘ fst post)
    bound = image-via (fst g ∘ fst post) (fst g ∘ fst H)
      (λ x → T.map (λ { (v , t) → v , cong (fst g) (sym (triangle v) ∙ cong (fst post) t) })
        (post-surjective 16 (lift₈ axes) (cf-up 8 10 axes connected) x)) on-product
