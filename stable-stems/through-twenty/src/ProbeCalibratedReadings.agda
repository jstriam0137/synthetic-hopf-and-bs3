{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCalibratedReadings where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import SuspendedProjectiveClass using (K)
import ProbeJointCharacter

private module ProbeCalibrationCharacter where
  -- The two degree-five operations give the same reading. Their pullback
  -- to either suspended projective test vanishes for dimensional reasons,
  -- while on K51 the only contribution comes from Sq² Sq¹.
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Bool using (false; true)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
  open import TowerProbe using (P; G; ip; iv)
  open import AdamsTerms using (H; module At)
  open import TowerProbeComparison using (X; module I)
  open import ProbeComparisonEntries using (iG; jv; ic; ι)
  open import ProbeCharacter using (χ; map; module B)
  open import SteenrodCoefficient using (module Window)
  open IsGroupHom

  module J = Window 50 3 using (module Basis; on-point; point; unique)

  Operation = (Y : Pointed₀) → AbGroupHom (H Y 54) (H Y 59)
  Natural : Operation → Type₁
  Natural F = {Y Z : Pointed₀} (f : Y →∙ Z) (z : fst (H Z 54)) →
    coHomFun∙ 59 f (fst (F Z) z) ≡ fst (F Y) (coHomFun∙ 54 f z)

  sq₅ sq₄₁ : Operation
  sq₅ Y = SqRed⁺Hom 54 5
  sq₄₁ Y = compGroupHom (SqRed⁺Hom 54 1) (SqRed⁺Hom 55 4)

  private
    module A = At (K 51) using (module R)
    module W = Window 50 8 using (module G; module R)
    u = ι 51
    t = SqRed⁺ 51 3 u
    s = SqRed⁺ 52 2 (SqRed⁺ 51 1 u)

    abstract
      nat₅ : Natural sq₅
      nat₅ = SqRed⁺-natural 54 5

      nat₄₁ : Natural sq₄₁
      nat₄₁ f z = SqRed⁺-natural 55 4 f (SqRed⁺ 54 1 z)
        ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 54 1 f z)

      kill₅ : fst (sq₅ (K 51)) t ≡ 0ₕ∙ 59
      kill₅ = A.R.faithful 59 _ _ (A.R.word-agrees 51 (5 ∷ 3 ∷ []) u
        ∙ sym (W.G.+IdR _) ∙ W.R.cancels 5 ((5 ∷ 3 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 59))))

      kill₄₁ : fst (sq₄₁ (K 51)) t ≡ 0ₕ∙ 59
      kill₄₁ = A.R.faithful 59 _ _ (A.R.word-agrees 51 (4 ∷ 1 ∷ 3 ∷ []) u
        ∙ sym (W.G.+IdR _) ∙ W.R.cancels 5 ((4 ∷ 1 ∷ 3 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 59))))

      switch : fst (sq₄₁ (K 51)) s ≡ fst (sq₅ (K 51)) s
      switch = A.R.faithful 59 _ _ (A.R.word-agrees 51 (4 ∷ 1 ∷ 2 ∷ 1 ∷ []) u
        ∙ sym (W.G.+IdR _) ∙ sym (W.R.sound 5 ((4 ∷ 1 ∷ 2 ∷ 1 ∷ []) ∷ []))
        ∙ W.R.sound 5 ((5 ∷ 2 ∷ 1 ∷ []) ∷ []) ∙ W.G.+IdR _
        ∙ sym (A.R.word-agrees 51 (5 ∷ 2 ∷ 1 ∷ []) u))

  module With (gen : J.Basis.Generate)
    (p : χ P) (gapP : (y : fst (H P 54)) → y ≡ 0ₕ∙ 54)
    (Y : Pointed₀) (test : χ Y) (gap : (y : fst (H Y 54)) → y ≡ 0ₕ∙ 54) (a : Y →∙ I.Z)
    (h : χ (K 51)) (hit : fst h (SqRed⁺ 54 5 s) ≡ true)
    (ψ : AbGroupHom (H (K 51) 54) Scalars) (three : fst ψ t ≡ false) (two-one : fst ψ s ≡ true)
    where

    module E = ProbeJointCharacter.With p h (map a test)

    private
      module Compare (F : Operation) (natural : Natural F)
        (kill : fst (F (K 51)) t ≡ 0ₕ∙ 59) (take : fst h (fst (F (K 51)) s) ≡ true) where
        r = compGroupHom (F (K 51)) h

        abstract
          same : (z : fst (H (K 51) 54)) → fst r z ≡ fst ψ z
          same = J.unique gen r ψ
            (cong (fst r) edge₁ ∙ take ∙ sym two-one ∙ cong (fst ψ) (sym edge₁) ,
             cong (fst r) edge₂ ∙ cong (fst h) kill ∙ pres1 (snd h)
               ∙ sym three ∙ cong (fst ψ) (sym edge₂) , tt)
            where
            edge₁ : J.point (2 ∷ 1 ∷ []) ≡ s
            edge₁ = sym (J.on-point (2 ∷ 1 ∷ []) refl) ∙ transportRefl s
            edge₂ : J.point (3 ∷ []) ≡ t
            edge₂ = sym (J.on-point (3 ∷ []) refl) ∙ transportRefl t

          evaluate : (z : fst (H X 54)) →
            fst E.test (fst (F X) z) ≡ fst ψ (coHomFun∙ 54 jv z)
          evaluate z = cong₂ B._+_ (cong₂ B._+_ left middle ∙ B.+IdL _) right
            ∙ B.+IdR (fst ψ (coHomFun∙ 54 jv z))
            where
            d : fst (H G 54)
            d = coHomFun∙ 54 iG z

            left : fst p (coHomFun∙ 59 ip (coHomFun∙ 59 iG (fst (F X) z))) ≡ false
            left = cong (fst p) (cong (coHomFun∙ 59 ip) (natural iG z) ∙ natural ip d
              ∙ cong (fst (F P)) (gapP _) ∙ pres1 (snd (F P))) ∙ pres1 (snd p)
            middle : fst h (coHomFun∙ 59 iv (coHomFun∙ 59 iG (fst (F X) z)))
              ≡ fst ψ (coHomFun∙ 54 jv z)
            middle = cong (fst h) (cong (coHomFun∙ 59 iv) (natural iG z) ∙ natural iv d)
              ∙ same (coHomFun∙ 54 iv d) ∙ cong (fst ψ) (Functor.compose ℤ/2 54 iv iG z)
            right : fst test (coHomFun∙ 59 a (coHomFun∙ 59 ic (fst (F X) z))) ≡ false
            right = cong (fst test) (cong (coHomFun∙ 59 a) (natural ic z) ∙ natural a (coHomFun∙ 54 ic z)
              ∙ cong (fst (F Y)) (gap _) ∙ pres1 (snd (F Y))) ∙ pres1 (snd test)

    abstract
      five : (z : fst (H X 54)) → fst E.test (SqRed⁺ 54 5 z) ≡ fst ψ (coHomFun∙ 54 jv z)
      five = Compare.evaluate sq₅ nat₅ kill₅ hit

      four-one : (z : fst (H X 54)) → fst E.test (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡ fst ψ (coHomFun∙ 54 jv z)
      four-one = Compare.evaluate sq₄₁ nat₄₁ kill₄₁ (cong (fst h) switch ∙ hit)

open import Cubical.Data.Bool using (true; false)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open import TowerProbeComparison using (X)
open import TowerProbeTests using (module FirstTest)
open import ProbeComparisonEntries using (jv; ι)
open import ProbeFirstMonomial using (pair)
open import ProbeCharacter using (χ)

import ProjectiveOverlap
import ProbeCharacterInputs
import TowerProbeLines as P
import TowerProbeSecond as V
import SingleEMBasis

private

  module E = ProbeCharacterInputs.Given pair using (i)
  module J = ProbeJointCharacter.With P.χp V.χv′ E.i using (test)

  abstract
    gap : (x : fst (H FirstTest.X 54)) → x ≡ 0ₕ∙ 54
    gap = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ST.∣_∣₂)
      (ProjectiveOverlap.clear 39 7 (K 54) (isConnectedEM 54) (hLevelEM ℤ/2 54) f)

test : χ X
test = J.test

module On (ψ : AbGroupHom (H (K 51) 54) Scalars)
  (three : fst ψ (SqRed⁺ 51 3 (ι 51)) ≡ false)
  (two-one : fst ψ (SqRed⁺ 52 2 (SqRed⁺ 51 1 (ι 51))) ≡ true) where
  private
    module R = ProbeCalibrationCharacter.With
      (SingleEMBasis.Window.generate 50 3 (47 , refl)) P.χp P.gap54
      FirstTest.X FirstTest.test gap (fst pair) V.χv′ V.read521 ψ three two-one

  abstract
    five : (z : fst (H X 54)) → fst test (SqRed⁺ 54 5 z) ≡ fst ψ (coHomFun∙ 54 jv z)
    five = R.five

    four-one : (z : fst (H X 54)) → fst test (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡ fst ψ (coHomFun∙ 54 jv z)
    four-one = R.four-one
