{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedNullHopf where

private
  module PrimitiveProjection where
    -- The two odd-primary obstructions depend only on the polarized
    -- comparison. Its construction may vary with the octonionic bundle.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat using (ℕ; _·_; isSetℕ)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.SeventhStem using (Projection; SphereFibre; G; K; AtOne; OddTests;
      stabilize; module Given)
    open import StemSeven.Stable using (from-spectrum; bridge; comparison-path)
    open import StemSeven.FourthStem using (eta-onto)
    open import StemSeven.ProjectiveFour using (Result)
    import StemSeven.FifthWitness as Fifth
    import BS3Cross as X
    import BS3AtThree as Three
    import HigherLoopFive as Five
    open import StableLine using (Reject)
    open import LineAxes using (quad-chart)
    open import LineSuspensions using (circle-chart)
    open import JoinCross using (derive)
    import LineFiveProduct as Product

    private
      abstract
        reject : Reject
        reject n = T.rec (isSetℕ _ _) λ { (g , h) → Five.divides n g h }

        exclude : Result → X.Result 768 → ⊥
        exclude w x = let c , k , q = derive circle-chart quad-chart 768 x in
          Product.On.impossible w c reject k q

        at-five : X.Result 768 → ⊥
        at-five x = T.rec isProp⊥ (λ w → exclude w x) (Fifth.On.build eta-onto)

    module At (p : Projection) (s : SphereFibre p)
      (e : (k : ℕ) → pos k ℤ[ G ]· ∣ suspMap 14 p ∣₂ ≡ 1π' 16 → T.∥ X.Result (16 · k) ∥₁) where
      private
        x = ∣ suspMap 14 p ∣₂
        σ = stabilize p
        module GK = GroupStr (snd K)
        module G9 = GroupStr (snd G)

        abstract
          restrict : (k : ℕ) → pos k ℤ[ K ]· σ ≡ GK.1g → T.∥ X.Result (16 · k) ∥₁
          restrict k z = e k (sym (retEq (fst bridge) _)
            ∙ cong (invEq (fst bridge)) (homPresℤ· (GroupEquiv→GroupHom bridge) x (pos k)
              ∙ cong (pos k ℤ[ K ]·_) (comparison-path p) ∙ z ∙ sym (IsGroupHom.pres1 (snd bridge)))
            ∙ retEq (fst bridge) G9.1g)

      abstract
        tests : OddTests K σ
        tests = (λ z → T.rec isProp⊥ Three.exclude (restrict 80 z)) ,
          (λ z → T.rec isProp⊥ at-five (restrict 48 z))

        generator : AtOne K σ
        generator = Given.at-projection p s tests

        at-nine : AtOne G ∣ suspMap 14 p ∣₂
        at-nine = from-spectrum (fst generator) ,
          cong (invEq (fst bridge)) (snd generator ∙ sym (comparison-path p))
            ∙ retEq (fst bridge) _

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos; ℤ)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Projection using (G)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import SuspensionComposition using (iterate)
open import LowProducts using (ν)
open import TenthSuspensions using (A)

import PolarizedProjection as P
private module Primitive = PrimitiveProjection
import ActionProduct
import NullHopf as H
import BetaOne as B
import MuProduct as M

-- The equivariant projection and the original marked projection need
-- not agree.  The former generates the whole group, so postcomposition
-- with ν kills the latter as well, already one step before stability.
module PrimitiveMark = Primitive.At P.projection P.spherical P.diagonal
module Rotation = ActionProduct.For P.H.p (snd P.projection) P.Action.equivariant

private
  e = PrimitiveMark.at-nine
  module C = Chart 239 G (fst e)
  h : GroupHom G (A 11)
  h = compGroupHom (iterate 15 8 5) (π'∘∙Hom 20 (ν 6))
  abstract
    hit : isInKer h C.generator
    hit = cong (fst h) (snd e) ∙ Rotation.product

abstract
  kills-seventh : (x : fst G) → isInKer h x
  kills-seventh x = cong (fst h) (sym (C.generates x)) ∙ homPresℤ· h C.generator k
    ∙ cong (k ℤ[ A 11 ]·_) hit ∙ rUnitℤ· (A 11) k
    where
    k : ℤ
    k = pos (fst (invEq (fst (fst e)) x))

  opposite : H.Opposite
  opposite = kills-seventh ∣ σ 0 ∣₂

  full : H.Full
  full = H.from-opposite opposite

  opposite-at-two : H.OppositeAtTwo
  opposite-at-two = cong (pos 3 ℤ[ A 11 ]·_) opposite ∙ rUnitℤ· (A 11) (pos 3)

  left : B.σ·α₁ ≡ 1π' 22
  left = B.σ·α₁-class ∙ cong (pos 16 ℤ[ A 12 ]·_) full ∙ rUnitℤ· (A 12) (pos 16)

  right : B.α₁·σ ≡ 1π' 22
  right = B.α₁·σ-class ∙ cong (pos 16 ℤ[ A 12 ]·_) (H.other-order full)
    ∙ rUnitℤ· (A 12) (pos 16)

  twelve : pos 12 ℤ[ A 12 ]· H.s₁₂ ≡ 1π' 22
  twelve = cong (pos 12 ℤ[ A 12 ]·_) full ∙ rUnitℤ· (A 12) (pos 12)

module Beta = B.IfProductsVanish left right
module Eta = M.IfTwelve twelve
module Whitehead = H.Vanishing (H.restrict full)
