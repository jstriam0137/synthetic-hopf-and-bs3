{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreEtaNuCone where

-- The four-cell complex with attaching sequence 2, η, ν
-- supports Sq⁴Sq²Sq¹. This holds for every pair of coextensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.Pushout as P
import JamesExact
import VanishingClient
import MooreEtaCone
import TopPinchGenerator
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
open import SeparatedCells using (H)
import CompareTop
import HopfReader
import Toda

open MooreEtaCone using (two; module C; module Support)
open ST using (∣_∣₂)

private
  module J = JamesExact.Cell 58 (sphereConnected 60) 58 two using (module At)
  abstract
    null : (f : S₊∙ 65 →∙ C.Cofiber) → T.∥ f ≡ const∙ _ _ ∥₁
    null f = Iso.fun ST.PathIdTrunc₀Iso (T.rec (ST.squash₂ _ _) (λ { (v , e) →
      sym e ∙ cong (fst i) (isContr→isProp (VanishingClient.fifth 53) v (1π' 65))
        ∙ IsGroupHom.pres1 (snd i) }) (J.At.exact 64 (54 , refl) ∣ f ∣₂
        (isContr→isProp (VanishingClient.fourth 55) _ (1π' 65))))
      where
      i : Cubical.Algebra.Group.Morphisms.GroupHom (Cubical.Homotopy.Group.Base.π'Gr 64 (S₊∙ 60))
        (Cubical.Homotopy.Group.Base.π'Gr 64 C.Cofiber)
      i = π'∘∙Hom 64 C.quotient

module At (η : S₊∙ 61 →∙ S₊∙ 60) (ν : S₊∙ 65 →∙ S₊∙ 62) where
  module M = MooreEtaCone.At η
  module Step (r : M.Right) where
    module U = M.Over r
    module E = Toda.Triple (idfun∙ C.Cofiber) U.c ν using (Right; coextension; lift; projection)
    open E public using (Right; coextension; projection)
    abstract
      right : T.∥ Right ∥₁
      right = null (U.c ∘∙ ν)

    private
      abstract
        gap : (x : H 66 U.A.Cofiber) → x ≡ 0ₕ∙ 66
        gap x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
          ∙ cong (fst L.connecting)
            (Sphere.Initial.other-degree 61 64 (λ h → <→≢ (2 , refl) (sym h)) z)
          ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x
            (Support.vanishes 64 (λ h → <→≢ (4 , refl) (sym h))
              (λ h → <→≢ (5 , refl) (sym h)) _))
          where module L = LES.Sequence U.c ℤ/2 65

      module Coordinates = TopPinchGenerator.At 60 U.c
        (Support.vanishes 61 (λ h → <→≢ (1 , refl) (sym h)) (λ h → <→≢ (2 , refl) (sym h)))
        using (generator)

    module Over (q : Right) where
      c = coextension q
      module A = PointedArrow c
      private
        module R = CompareTop.Attach.Along 61 63 (2 , refl) c (suspMap 64 ν) projection (E.lift q) gap
          using (module F; extends; reflects)
        gen : H 63 (S₊∙ 63)
        gen = ST.∣ Sphere.Initial.fundamental 62 ∣₂

      abstract
        small : (d : ℕ) → 2 + d < 60 → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ (2 + d)
        small d low x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
          ∙ cong (fst L.connecting)
            (Sphere.Initial.other-degree 65 d (λ t → <→≢ (<-trans low (6 , refl)) (cong suc t)) z)
          ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x (U.small d low _))
          where module L = LES.Sequence c ℤ/2 (suc d)

        upper : HopfReader.At.Detects 63 4 66 (suspMap 64 ν) →
          (x : H 63 A.Cofiber) → ¬ (coHomFun∙ 63 A.quotient x ≡ 0ₕ∙ 63) →
          ¬ (Sq.SqRed⁺ 63 4 x ≡ 0ₕ∙ 67)
        upper sq x nz zero = T.rec Empty.isProp⊥ (λ { (y , p , e) →
          sq y (λ q → Parity.Sphere.fundamental-nonzero 61 (sym p ∙ q))
            (R.reflects (Sq.SqRed⁺ 63 4 y)
              (Sq.SqRed⁺-natural 63 4 R.F.map y ∙ cong (Sq.SqRed⁺ 63 4) e ∙ zero)) })
          (R.extends gen x (Coordinates.generator _ nz))

        detects : HopfReader.At.Detects 61 2 62 (suspMap 60 η) →
          HopfReader.At.Detects 63 4 66 (suspMap 64 ν) →
          (x : H 60 A.Cofiber) → ¬ (coHomFun∙ 60 C.quotient (coHomFun∙ 60 U.A.quotient
            (coHomFun∙ 60 A.quotient x)) ≡ 0ₕ∙ 60) →
          ¬ (Sq.SqRed⁺ 63 4 (Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 x)) ≡ 0ₕ∙ 67)
        detects sq n x nz = upper n (Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 x))
          (λ z → U.detects sq (coHomFun∙ 60 A.quotient x) nz
            (sym (Sq.SqRed⁺-natural 61 2 A.quotient (Sq.SqRed⁺ 60 1 x)
              ∙ cong (Sq.SqRed⁺ 61 2) (Sq.SqRed⁺-natural 60 1 A.quotient x)) ∙ z))
