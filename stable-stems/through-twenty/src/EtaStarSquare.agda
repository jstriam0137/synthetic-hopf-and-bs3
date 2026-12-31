{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarSquare where

-- The extra 53-cell of C(2σ) does not spoil detection by a square
-- after lifting the attaching map to C(2σ).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Data.Empty
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import SeparatedCells using (H)
import CompareTop
import EtaStarCone
import EtaStarCoordinates

module Test {m : ℕ} (h : S₊∙ (61 + m) →∙ S₊∙ 60) where
  private module B = PointedArrow (suspMap (60 + m) h)
  Detects : Type
  Detects = (x : H 61 B.Cofiber) → ¬ (coHomFun∙ 61 B.quotient x ≡ 0ₕ∙ 61) →
    ¬ (Sq.SqRed⁺ 61 (2 + m) x ≡ 0ₕ∙ (63 + m))

module At {m : ℕ} {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
  (h : S₊∙ (61 + m) →∙ S₊∙ 60) where
  private
    module E = EtaStarCone.Level.At u a h using (C; Right; coextension; projection; projects)
    module Hc = EtaStarCoordinates.At u a h using (off; second)
    open E using (C; Right; coextension; projection)
    abstract
      gap : (x : H (62 + m) C) → x ≡ 0ₕ∙ (62 + m)
      gap = Hc.off (60 + m) (λ p → <→≢ (m , +-comm m 62) (sym p))
        (λ p → <→≢ (<-trans (7 , refl) (m , +-comm m 62)) (sym p))

  module Over (r : Right) where
    c = coextension r
    module A = PointedArrow c
    private
      module R = CompareTop.Attach.Along 59 (59 + m) (m , +-comm m 61) c (suspMap (60 + m) h) projection (E.projects r) gap
        using (module F; extends; reflects)
      open Test h using (Detects)
      gen : H 61 (S₊∙ 61)
      gen = ST.∣ Sphere.Initial.fundamental 60 ∣₂

    abstract
      off : (d : ℕ) → 2 + d < 61 → ¬ (2 + d ≡ 53) → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ (2 + d)
      off d low sep x = PT.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
        ∙ cong (fst L.connecting)
          (Sphere.Initial.other-degree (61 + m) d (λ t → <→≢ (<-trans low (suc m , cong suc (+-comm m 62))) (cong suc t)) z)
        ∙ IsGroupHom.pres1 (snd L.connecting) })
        (L.kernel-quotient-image-connecting x
          (Hc.off d (<→≢ low) sep _))
        where module L = LES.Sequence c ℤ/2 (suc d)

      small : (d : ℕ) → 2 + d < 53 → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ (2 + d)
      small d low = off d (<-trans low (7 , refl)) (<→≢ low)

      detects : Detects → (x : H 61 A.Cofiber) →
        ¬ (coHomFun∙ 61 A.quotient x ≡ 0ₕ∙ 61) → ¬ (Sq.SqRed⁺ 61 (2 + m) x ≡ 0ₕ∙ (63 + m))
      detects sq x nz zero = PT.rec Cubical.Data.Empty.isProp⊥
        (λ { (y , p , e) → sq y (λ q → Parity.Sphere.fundamental-nonzero 59 (sym p ∙ q))
          (R.reflects (Sq.SqRed⁺ 61 (2 + m) y)
            (Sq.SqRed⁺-natural 61 (2 + m) R.F.map y ∙ cong (Sq.SqRed⁺ 61 (2 + m)) e ∙ zero)) })
        (R.extends gen x (Hc.second _ nz))
