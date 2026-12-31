{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreEtaCone where

-- The coextension of η across twice the identity gives a
-- three-cell complex in degrees 60, 61 and 63. Its bottom class
-- is detected by Sq²Sq¹ regardless of the nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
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
import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore
import HopfInvariantOne.Geometry.SphericalInitialLifts as Twice
import TopPinchGenerator
import CompareTop
import HopfReader
import Toda

two = Twice.Initial.twice 58
module C = PointedArrow two
module Support = Cells.At 59 59 two
private
  module Coordinates = TopPinchGenerator.At 58 two
    (Sphere.Initial.other-degree 59 60 (λ p → <→≢ (0 , refl) (sym p))) using (generator)
  gap : (x : H 62 C.Cofiber) → x ≡ 0ₕ∙ 62
  gap = Support.vanishes 60 (λ p → <→≢ (0 , refl) (sym p)) (λ p → <→≢ (1 , refl) (sym p))

module At (η : S₊∙ 61 →∙ S₊∙ 60) where
  module E = Toda.Triple (idfun∙ (S₊∙ 60)) two η
  open E public using (Right; coextension; projection)
  module Over (r : Right) where
    c = coextension r
    module A = PointedArrow c
    private
      module R = CompareTop.Attach.Along 59 59 (0 , refl) c (suspMap 60 η) projection (E.lift r) gap
        using (module F; extends; reflects)
      gen : H 61 (S₊∙ 61)
      gen = ST.∣ Sphere.Initial.fundamental 60 ∣₂

    abstract
      small : (d : ℕ) → 2 + d < 60 → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ (2 + d)
      small d low x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
        ∙ cong (fst L.connecting)
          (Sphere.Initial.other-degree 61 d (λ t → <→≢ (<-trans low (2 , refl)) (cong suc t)) z)
        ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x
          (Support.vanishes d (λ p → <→≢ (<-trans low (0 , refl)) (cong suc p)) (<→≢ low) _))
        where module L = LES.Sequence c ℤ/2 (suc d)

      upper : HopfReader.At.Detects 61 2 62 (suspMap 60 η) →
        (x : H 61 A.Cofiber) → ¬ (coHomFun∙ 61 A.quotient x ≡ 0ₕ∙ 61) →
        ¬ (Sq.SqRed⁺ 61 2 x ≡ 0ₕ∙ 63)
      upper sq x nz zero = T.rec Empty.isProp⊥ (λ { (y , p , e) →
        sq y (λ q → Parity.Sphere.fundamental-nonzero 59 (sym p ∙ q))
          (R.reflects (Sq.SqRed⁺ 61 2 y)
            (Sq.SqRed⁺-natural 61 2 R.F.map y ∙ cong (Sq.SqRed⁺ 61 2) e ∙ zero)) })
        (R.extends gen x (Coordinates.generator _ nz))

      detects : HopfReader.At.Detects 61 2 62 (suspMap 60 η) →
        (x : H 60 A.Cofiber) → ¬ (coHomFun∙ 60 C.quotient (coHomFun∙ 60 A.quotient x) ≡ 0ₕ∙ 60) →
        ¬ (Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 x) ≡ 0ₕ∙ 63)
      detects sq x nz = upper sq (Sq.SqRed⁺ 60 1 x)
        (λ z → Moore.At.detects 58 (coHomFun∙ 60 A.quotient x) nz
          (sym (Sq.SqRed⁺-natural 60 1 A.quotient x) ∙ z))
