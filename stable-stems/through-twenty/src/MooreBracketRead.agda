{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreBracketRead where

-- A filtration-independent Moore-bracket test. If a pair of rows
-- restricts to Sq²Sq¹ on the coextension cone, a detected x with
-- 2x = 0 supplies a detected lift of a member of ⟨x,2,η⟩.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfReader
import Toda

private module MooreHopfCone where
  -- Coextend a Hopf map through the degree-two Moore space.
  -- The three cells are detected by the composite SqʳSq¹.
  open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢; suc-≤-suc)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
  import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
  open import SeparatedCells using (H)
  import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore
  import HopfInvariantOne.Geometry.SphericalInitialLifts as Twice
  import TopPinchGenerator
  import CompareTop

  module At (n m : ℕ) (lt : suc n < suc m) where
    two = Twice.Initial.twice n
    module C = PointedArrow two
    module Support = Cells.At (suc n) (suc n) two
    private
      module Coordinates = TopPinchGenerator.At n two
        (Sphere.Initial.other-degree (suc n) (2 + n) (λ p → <→≢ (0 , refl) (sym p)))
      gap : (x : H (3 + m) C.Cofiber) → x ≡ 0ₕ∙ _
      gap = Support.vanishes (suc m)
        (λ p → <→≢ (suc-≤-suc lt) (sym p))
        (λ p → <→≢ (<-trans (suc-≤-suc lt) (0 , refl)) (sym p))

    module By (f : S₊∙ (2 + m) →∙ S₊∙ (2 + n)) where
      module E = Toda.Triple (idfun∙ (S₊∙ (2 + n))) two f
      open E public using (Right; coextension; projection)
      module Over (r : Right) where
        c = coextension r
        module A = PointedArrow c
        private
          module R = CompareTop.Attach.Along (suc n) m (suc-≤-suc lt) c
            (suspMap (suc m) f) projection (E.lift r) gap
          gen : H (3 + n) (S₊∙ (3 + n))
          gen = ST.∣ Sphere.Initial.fundamental (2 + n) ∣₂
          Reflect : ℕ → Type
          Reflect d = (x : H d R.B.Cofiber) → coHomFun∙ d R.F.map x ≡ 0ₕ∙ _ → x ≡ 0ₕ∙ _

        abstract
          small : (d : ℕ) → 2 + d < 2 + n → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ _
          small d low x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
            ∙ cong (fst L.connecting)
              (Sphere.Initial.other-degree (2 + m) d
                (λ t → <→≢ (<-trans low (<-trans (suc-≤-suc lt) (1 , refl))) (cong suc t)) z)
            ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x
              (Support.vanishes d (λ p → <→≢ (<-trans low (0 , refl)) (cong suc p)) (<→≢ low) _))
            where module L = LES.Sequence c ℤ/2 (suc d)

        module Test (i : ℕ) (top : (3 + n) + i ≡ 4 + m)
          (sq : HopfReader.At.Detects (3 + n) i (3 + m) (suspMap (suc m) f)) where
          private
            Upper : ℕ → Type
            Upper d = (x : H d A.Cofiber) → ¬ (coHomFun∙ d A.quotient x ≡ 0ₕ∙ d) →
              ¬ (Sq.SqRed⁺ d i x ≡ 0ₕ∙ _)
            abstract
              upper : Upper (3 + n)
              upper x nz zero = T.rec Empty.isProp⊥ (λ { (y , p , e) →
                sq y (λ q → Parity.Sphere.fundamental-nonzero (suc n) (sym p ∙ q))
                  (subst Reflect (sym top) R.reflects (Sq.SqRed⁺ (3 + n) i y)
                    (Sq.SqRed⁺-natural (3 + n) i R.F.map y
                      ∙ cong (Sq.SqRed⁺ (3 + n) i) e ∙ zero)) })
                (R.extends gen x (Coordinates.generator _ nz))

          abstract
            detects : (mid : (2 + n) + 1 ≡ 3 + n) → (x : H (2 + n) A.Cofiber) →
              ¬ (coHomFun∙ (2 + n) C.quotient (coHomFun∙ (2 + n) A.quotient x) ≡ 0ₕ∙ _) →
              ¬ (Sq.SqRed⁺ ((2 + n) + 1) i (Sq.SqRed⁺ (2 + n) 1 x) ≡ 0ₕ∙ _)
            detects mid x nz = subst Upper (sym mid) upper (Sq.SqRed⁺ (2 + n) 1 x)
              (λ z → Moore.At.detects n (coHomFun∙ (2 + n) A.quotient x) nz
                (sym (Sq.SqRed⁺-natural (2 + n) 1 A.quotient x) ∙ z))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import BinaryTowerLES using (V; module SphereDouble; module Op)

import EvaluateLift
import AdamsDoubleReadout as Read
import LiftRepresentatives
import TodaPostcomposition
open ST using (∣_∣₂)

module By (n : ℕ) (η : S₊∙ (3 + n) →∙ S₊∙ (2 + n)) where
  module Cone = MooreHopfCone.At n (suc n) (0 , refl)
  module M = Cone.By η
  open Cone using (module C; two)
  HopfTest = HopfReader.At.Detects (3 + n) 2 (4 + n) (suspMap (2 + n) η)

  module At {X L : Pointed₀} (q : X →∙ L) (a : coHomRed (2 + n) ℤ/2 L) where
    private module V₀ = EvaluateLift.At q
    open V₀ using (Y; p)
    y = coHomFun∙ (2 + n) q a
    module Step (b : coHomRed (4 + n) ℤ/2 Y) (d : coHomRed (5 + n) ℤ/2 L)
      (bd : V₀.Boundary (4 + n) b d) (sq : HopfTest)
      (mid : (2 + n) + 1 ≡ 3 + n) (top : (3 + n) + 2 ≡ 5 + n)
      (leading : (r : M.Right) (z : M.Over.A.Cofiber r →∙ L) →
        coHomFun∙ (5 + n) z d ≡ 0ₕ∙ _ →
        Sq.SqRed⁺ ((2 + n) + 1) 2 (Sq.SqRed⁺ (2 + n) 1 (coHomFun∙ (2 + n) z a)) ≡ 0ₕ∙ _) where

      abstract
        reads : (w : C.Cofiber →∙ X) (r : M.Right) (v : S₊∙ (4 + n) →∙ Y) →
          p ∘∙ v ≡ w ∘∙ M.coextension r → Read.At.Reads n (w ∘∙ C.quotient) y →
          Read.At.Reads (2 + n) v b
        reads w r v e nz = F.detects (4 + n) b d bd
          (λ z → M.Over.Test.detects r 2 top sq mid (coHomFun∙ (2 + n) F.evaluate a)
            (λ h → nz (sym restrict ∙ h)) (leading r F.evaluate z))
          where
          module F = V₀.On (M.coextension r) w v e
          restrict : coHomFun∙ (2 + n) C.quotient (coHomFun∙ (2 + n) F.B.quotient
            (coHomFun∙ (2 + n) F.evaluate a)) ≡ coHomFun∙ (2 + n) (w ∘∙ C.quotient) y
          restrict = cong (coHomFun∙ (2 + n) C.quotient) (F.restrict (2 + n) a)
            ∙ Exact.Functor.compose ℤ/2 (2 + n) C.quotient w y

      Detected : (S₊∙ (2 + n) →∙ X) → Type
      Detected u = T.∥ Σ[ w ∈ (S₊∙ (4 + n) →∙ Y) ] Read.At.Reads (2 + n) w b ×
        Toda.Triple.InBracket u two η ∣ p ∘∙ w ∣₂ ∥₁

      module Given (u : S₊∙ (2 + n) →∙ X) (nz : Read.At.Reads n u y)
        (e : Op.twice (V (suc n) X) ∣ u ∣₂ ≡ 1π' (2 + n)) where
        private module J = Toda.Triple u two η
        module W = TodaPostcomposition.Along u (idfun∙ (S₊∙ (2 + n))) u (∘∙-idˡ u) two η
        abstract
          left : T.∥ J.Left ∥₁
          left = Iso.fun ST.PathIdTrunc₀Iso (cong ∣_∣₂ (SphereDouble.double n u) ∙ e)

          detected : isSurjective (π'∘∙Hom (3 + n) p) → T.∥ M.Right ∥₁ → Detected u
          detected onto = T.rec2 T.squash₁ witness left
            where
            witness : (l : J.Left) (r : J.Right) → Detected u
            witness l r = T.rec T.squash₁ (λ { (v , z) → T.map
              (λ { ((w , h) , _) → w ,
                reads (J.extension l) r w (h ∙ cong (J.extension l ∘∙_) (W.same r))
                  (subst (λ z → Read.At.Reads n z y) (sym (C.specified-extension-codomain u l)) nz) ,
                T.∣ l , r , cong ∣_∣₂ (sym h) ∣₁ })
              (LiftRepresentatives.Along.realize (3 + n) p
                (J.extension l ∘∙ J.coextension r) v z) }) (onto (J.value l r))
