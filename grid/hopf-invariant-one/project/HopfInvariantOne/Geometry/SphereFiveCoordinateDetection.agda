{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereFiveCoordinateDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.AttachingConeBottomWitness as Bot
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
module At (k : ℕ) (j : Fin 5) (a : ℕ) (above : (2 + k) ≤ suc a)
  (f : S₊∙ (suc a) →∙ S₊∙ (2 + k)) (r : Five.At.Stage.R.RealizationData (suc k))
  (v : S₊∙ (suc a) →∙ Sphere.Initial.S.next (suc k))
  (over : Sphere.Initial.S.projection (suc k) ∘∙ v ≡ f) where
  private
    module I = Sphere.Initial (suc k) using (module S; fundamental)
    module S = Five.At (suc k) using (fundamental)
    t = suc (Five.shift j)
    d = (suc k) + t
    module C = Cof.PointedArrow f using (Cofiber; quotient)
    module L = LES.Sequence f ℤ/2 d using (connecting)
    module M = Square.At f I.S.projection v (idfun∙ (S₊∙ (2 + k))) (λ x i → over (~ i) .fst x) using (map; module In)
    module B = Bot.At k a (suc d) above f (Sq.Sq⁺∙ (2 + k) t) using (detects-extension)
    y = coHomFun∙ (2 + k) M.map S.fundamental
    bottom : coHomFun∙ (2 + k) C.quotient y ≡ ST.∣ I.fundamental ∣₂
    bottom = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (2 + k)) refl)

  coordinate-detects : (x : coHomRed (2 + k) ℤ/2 C.Cofiber)
    → ¬ (Sq.SqRed⁺ {A = C.Cofiber} (2 + k) t x ≡ 0ₕ∙ (suc d))
    → ¬ (coHomFun∙ d v ST.∣ r .fst j ∣₂ ≡ 0ₕ∙ d)
  coordinate-detects x detected null = B.detects-extension x y detected bottom
    (sym (Sq.SqRed⁺-natural (2 + k) t M.map S.fundamental)
    ∙ cong (coHomFun∙ (suc d) M.map) (sym (r .snd j))
    ∙ M.In.connecting-square ℤ/2 d ST.∣ r .fst j ∣₂
    ∙ cong (L.connecting .fst) null
    ∙ IsGroupHom.pres1 (L.connecting .snd))
