{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.ChartCohomology where

-- Cohomology transfer by the actual calibrated classifying maps.  The
-- carriers remain set truncations of maps, and all restriction squares
-- are equalities for those literal pullbacks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr; πFun)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as H
import SyntheticGeometry.BS3.FiniteExtensions.ChartClassifier as C

private
  variable ℓX ℓY ℓG ℓK ℓZ ℓA : Level

loop-classes : (X : Pointed ℓX) (cx : isConnected 2 (typ X))
  {G : Group ℓG} (e : GroupIso (πGr 0 X) G)
  (tx : isGroupoid (Tr.∥ typ X ∥ 4)) (Z : Pointed ℓZ)
  → isOfHLevel 4 (pt Z ≡ pt Z)
  → GroupIso (H.Maps.group (EM.EM₁ G) Z) (H.Maps.group (typ X) Z)
loop-classes X cx e tx Z tz =
  ST.setTruncIso (C.Classifier.Classes.maps-iso X cx e tx (pt Z ≡ pt Z) tz) ,
  H.pull (C.Classifier.classify X cx e .fst) Z .snd

classes : (X : Pointed ℓX) (cx : isConnected 2 (typ X))
  {G : Group ℓG} (e : GroupIso (πGr 0 X) G)
  (tx : isGroupoid (Tr.∥ typ X ∥ 4)) (A : AbGroup ℓA)
  → GroupIso (AbGroup→Group (H.second (EM.EM₁ G) A)) (AbGroup→Group (H.second (typ X) A))
classes X cx e tx A = loop-classes X cx e tx (EM∙ A 3) (hLevelEM A 3 _ _)

natural : {X : Pointed ℓX} {Y : Pointed ℓY}
  (cx : isConnected 2 (typ X)) (cy : isConnected 2 (typ Y))
  {G : Group ℓG} {K : Group ℓK}
  (ex : GroupIso (πGr 0 X) G) (ey : GroupIso (πGr 0 Y) K)
  (f : X →∙ Y) (g : GroupHom G K)
  (square : (p : πGr 0 X .fst) → Iso.fun (ey .fst) (πFun 0 f p) ≡ g .fst (Iso.fun (ex .fst) p))
  (Z : Pointed ℓZ) (a : H.Maps.Classes (EM.EM₁ K) Z)
  → H.pull (f .fst) Z .fst (H.pull (C.Classifier.classify Y cy ey .fst) Z .fst a)
    ≡ H.pull (C.Classifier.classify X cx ex .fst) Z .fst (H.pull (C.bmap g .fst) Z .fst a)
natural cx cy ex ey f g square Z = ST.elim
  (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ a → cong ST.∣_∣₂ (funExt (λ x → cong a (C.natural cx cy ex ey f g square x))))
