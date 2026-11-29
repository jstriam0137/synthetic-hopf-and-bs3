{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.ChamberSpikeCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_; true≢false)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.HITs.S1 as C
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.SphereSpikes as Sphere
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Cellular.ChamberCollection as CC
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as Dual
import SyntheticGeometry.Octahedral.ChamberSpikes as Spikes
import SyntheticGeometry.BS3.Octahedral.NumericDiskLabels as D
import SyntheticGeometry.BS3.Octahedral.NumericConeSphere as Geometry

double-unit : {ℓ : Level} {A : Type ℓ} {x y : A} (p : x ≡ y) → refl ∙∙ p ∙∙ refl ≡ p
double-unit p = doubleCompPath-elim refl p refl
  ∙ cong (_∙ refl) (sym (lUnit p)) ∙ sym (rUnit p)

after-reindex : Geometry.S.Full → S.Susp C.S¹
after-reindex = P.PushoutSusp→Susp ∘ fst Geometry.collapse-disk ∘ Geometry.S.to-attached

pole : D.DiskTriangle ⊎ Unit → S.Susp C.S¹
pole k = after-reindex (P.inr k)
meridian : (k : D.DiskTriangle ⊎ Unit) → C.S¹ → S.north ≡ pole k
meridian (inl _) theta = refl
meridian (inr _) theta = S.merid theta

collapse : N.NumericCone → S.Susp C.S¹
collapse (P.inl _) = S.north
collapse (P.inr t) = pole (D.split-label t)
collapse (P.push (t , theta) i) = meridian (D.split-label t) theta i

last-stage : (k : D.DiskTriangle ⊎ Unit) (theta : C.S¹)
  → cong after-reindex (P.push (k , theta)) ≡ meridian k theta
last-stage (inl _) theta = refl
last-stage (inr tt) theta = cong (cong P.PushoutSusp→Susp) (double-unit (P.push theta))

constructor-readback : (t : N.Triangle) (theta : C.S¹)
  → cong (fst Geometry.numeric-cone-sphere) (P.push (t , theta)) ≡ meridian (D.split-label t) theta
constructor-readback N.T-t00001 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00001 , theta))) ∙ last-stage (D.split-label N.T-t00001) theta
constructor-readback N.T-t00002 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00002 , theta))) ∙ last-stage (D.split-label N.T-t00002) theta
constructor-readback N.T-t00010 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00010 , theta))) ∙ last-stage (D.split-label N.T-t00010) theta
constructor-readback N.T-t00012 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00012 , theta))) ∙ last-stage (D.split-label N.T-t00012) theta
constructor-readback N.T-t00020 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00020 , theta))) ∙ last-stage (D.split-label N.T-t00020) theta
constructor-readback N.T-t00021 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00021 , theta))) ∙ last-stage (D.split-label N.T-t00021) theta
constructor-readback N.T-t10001 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10001 , theta))) ∙ last-stage (D.split-label N.T-t10001) theta
constructor-readback N.T-t10002 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10002 , theta))) ∙ last-stage (D.split-label N.T-t10002) theta
constructor-readback N.T-t10010 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10010 , theta))) ∙ last-stage (D.split-label N.T-t10010) theta
constructor-readback N.T-t10012 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10012 , theta))) ∙ last-stage (D.split-label N.T-t10012) theta
constructor-readback N.T-t10020 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10020 , theta))) ∙ last-stage (D.split-label N.T-t10020) theta
constructor-readback N.T-t10021 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10021 , theta))) ∙ last-stage (D.split-label N.T-t10021) theta
constructor-readback N.T-t01001 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01001 , theta))) ∙ last-stage (D.split-label N.T-t01001) theta
constructor-readback N.T-t01002 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01002 , theta))) ∙ last-stage (D.split-label N.T-t01002) theta
constructor-readback N.T-t01010 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01010 , theta))) ∙ last-stage (D.split-label N.T-t01010) theta
constructor-readback N.T-t01012 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01012 , theta))) ∙ last-stage (D.split-label N.T-t01012) theta
constructor-readback N.T-t01020 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01020 , theta))) ∙ last-stage (D.split-label N.T-t01020) theta
constructor-readback N.T-t01021 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01021 , theta))) ∙ last-stage (D.split-label N.T-t01021) theta
constructor-readback N.T-t11001 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11001 , theta))) ∙ last-stage (D.split-label N.T-t11001) theta
constructor-readback N.T-t11002 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11002 , theta))) ∙ last-stage (D.split-label N.T-t11002) theta
constructor-readback N.T-t11010 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11010 , theta))) ∙ last-stage (D.split-label N.T-t11010) theta
constructor-readback N.T-t11012 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11012 , theta))) ∙ last-stage (D.split-label N.T-t11012) theta
constructor-readback N.T-t11020 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11020 , theta))) ∙ last-stage (D.split-label N.T-t11020) theta
constructor-readback N.T-t11021 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11021 , theta))) ∙ last-stage (D.split-label N.T-t11021) theta
constructor-readback N.T-t00101 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00101 , theta))) ∙ last-stage (D.split-label N.T-t00101) theta
constructor-readback N.T-t00102 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00102 , theta))) ∙ last-stage (D.split-label N.T-t00102) theta
constructor-readback N.T-t00110 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00110 , theta))) ∙ last-stage (D.split-label N.T-t00110) theta
constructor-readback N.T-t00112 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00112 , theta))) ∙ last-stage (D.split-label N.T-t00112) theta
constructor-readback N.T-t00120 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00120 , theta))) ∙ last-stage (D.split-label N.T-t00120) theta
constructor-readback N.T-t00121 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t00121 , theta))) ∙ last-stage (D.split-label N.T-t00121) theta
constructor-readback N.T-t10101 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10101 , theta))) ∙ last-stage (D.split-label N.T-t10101) theta
constructor-readback N.T-t10102 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10102 , theta))) ∙ last-stage (D.split-label N.T-t10102) theta
constructor-readback N.T-t10110 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10110 , theta))) ∙ last-stage (D.split-label N.T-t10110) theta
constructor-readback N.T-t10112 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10112 , theta))) ∙ last-stage (D.split-label N.T-t10112) theta
constructor-readback N.T-t10120 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10120 , theta))) ∙ last-stage (D.split-label N.T-t10120) theta
constructor-readback N.T-t10121 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t10121 , theta))) ∙ last-stage (D.split-label N.T-t10121) theta
constructor-readback N.T-t01101 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01101 , theta))) ∙ last-stage (D.split-label N.T-t01101) theta
constructor-readback N.T-t01102 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01102 , theta))) ∙ last-stage (D.split-label N.T-t01102) theta
constructor-readback N.T-t01110 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01110 , theta))) ∙ last-stage (D.split-label N.T-t01110) theta
constructor-readback N.T-t01112 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01112 , theta))) ∙ last-stage (D.split-label N.T-t01112) theta
constructor-readback N.T-t01120 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01120 , theta))) ∙ last-stage (D.split-label N.T-t01120) theta
constructor-readback N.T-t01121 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t01121 , theta))) ∙ last-stage (D.split-label N.T-t01121) theta
constructor-readback N.T-t11101 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11101 , theta))) ∙ last-stage (D.split-label N.T-t11101) theta
constructor-readback N.T-t11102 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11102 , theta))) ∙ last-stage (D.split-label N.T-t11102) theta
constructor-readback N.T-t11110 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11110 , theta))) ∙ last-stage (D.split-label N.T-t11110) theta
constructor-readback N.T-t11112 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11112 , theta))) ∙ last-stage (D.split-label N.T-t11112) theta
constructor-readback N.T-t11120 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11120 , theta))) ∙ last-stage (D.split-label N.T-t11120) theta
constructor-readback N.T-t11121 theta = cong (cong after-reindex)
  (double-unit (P.push (D.split-label N.T-t11121 , theta))) ∙ last-stage (D.split-label N.T-t11121) theta

collapse-comparison : fst Geometry.numeric-cone-sphere ≡ collapse
collapse-comparison = funExt λ
  { (P.inl _) → refl
  ; (P.inr t) → refl
  ; (P.push (t , theta) i) j → constructor-readback t theta j i }

collapse-equiv : N.NumericCone ≃ S.Susp C.S¹
collapse-equiv = collapse , subst isEquiv collapse-comparison (snd Geometry.numeric-cone-sphere)

indicator : N.Triangle → Bool
indicator N.T-t00001 = true
indicator N.T-t00002 = false
indicator N.T-t00010 = false
indicator N.T-t00012 = false
indicator N.T-t00020 = false
indicator N.T-t00021 = false
indicator N.T-t10001 = false
indicator N.T-t10002 = false
indicator N.T-t10010 = false
indicator N.T-t10012 = false
indicator N.T-t10020 = false
indicator N.T-t10021 = false
indicator N.T-t01001 = false
indicator N.T-t01002 = false
indicator N.T-t01010 = false
indicator N.T-t01012 = false
indicator N.T-t01020 = false
indicator N.T-t01021 = false
indicator N.T-t11001 = false
indicator N.T-t11002 = false
indicator N.T-t11010 = false
indicator N.T-t11012 = false
indicator N.T-t11020 = false
indicator N.T-t11021 = false
indicator N.T-t00101 = false
indicator N.T-t00102 = false
indicator N.T-t00110 = false
indicator N.T-t00112 = false
indicator N.T-t00120 = false
indicator N.T-t00121 = false
indicator N.T-t10101 = false
indicator N.T-t10102 = false
indicator N.T-t10110 = false
indicator N.T-t10112 = false
indicator N.T-t10120 = false
indicator N.T-t10121 = false
indicator N.T-t01101 = false
indicator N.T-t01102 = false
indicator N.T-t01110 = false
indicator N.T-t01112 = false
indicator N.T-t01120 = false
indicator N.T-t01121 = false
indicator N.T-t11101 = false
indicator N.T-t11102 = false
indicator N.T-t11110 = false
indicator N.T-t11112 = false
indicator N.T-t11120 = false
indicator N.T-t11121 = false

selector-readback : (t : N.Triangle) → CC.test Dual.triangle-discrete N.T-t00001 t ≡ indicator t
selector-readback N.T-t00001 = CC.test-self Dual.triangle-discrete N.T-t00001
selector-readback N.T-t00002 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00002
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00010 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00010
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00012 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00012
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00020 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00020
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00021 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00021
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10001 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10001
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10002 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10002
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10010 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10010
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10012 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10012
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10020 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10020
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10021 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10021
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01001 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01001
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01002 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01002
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01010 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01010
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01012 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01012
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01020 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01020
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01021 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01021
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11001 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11001
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11002 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11002
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11010 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11010
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11012 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11012
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11020 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11020
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11021 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11021
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00101 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00101
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00102 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00102
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00110 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00110
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00112 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00112
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00120 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00120
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t00121 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t00121
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10101 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10101
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10102 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10102
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10110 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10110
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10112 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10112
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10120 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10120
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t10121 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t10121
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01101 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01101
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01102 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01102
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01110 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01110
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01112 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01112
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01120 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01120
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t01121 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t01121
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11101 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11101
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11102 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11102
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11110 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11110
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11112 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11112
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11120 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11120
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))
selector-readback N.T-t11121 = CC.test-other Dual.triangle-discrete N.T-t00001 N.T-t11121
  (λ p → true≢false (cong (Dual.same-face N.T-t00001) p))

module Maps {ℓ : Level} (Y : Type ℓ) where
  module Spheres = Sphere.Maps Y
  open Spheres using (Coefficients)
  root-spike : Coefficients → N.NumericCone → Y
  root-spike (y , u) = Spikes.Maps.spike (Y , y) N.T-t00001 u

  wave-zero : (y : Y) (theta : C.S¹) → CP.wave {Z = Y , y} refl theta ≡ refl
  wave-zero y C.base = refl
  wave-zero y (C.loop i) = refl
  sphere-meridian : (c : Coefficients) (theta : C.S¹)
    → cong (Spheres.spike c) (S.merid theta) ≡ CP.wave {Z = Y , fst c} (snd c) theta
  sphere-meridian c C.base = refl
  sphere-meridian c (C.loop i) = refl

  root-readback : (c : Coefficients) (x : N.NumericCone)
    → root-spike c x ≡ Spheres.spike c (collapse x)
  root-readback c (P.inl x) = refl
  root-readback c (P.inr N.T-t00001) = refl
  root-readback c (P.inr N.T-t00002) = refl
  root-readback c (P.inr N.T-t00010) = refl
  root-readback c (P.inr N.T-t00012) = refl
  root-readback c (P.inr N.T-t00020) = refl
  root-readback c (P.inr N.T-t00021) = refl
  root-readback c (P.inr N.T-t10001) = refl
  root-readback c (P.inr N.T-t10002) = refl
  root-readback c (P.inr N.T-t10010) = refl
  root-readback c (P.inr N.T-t10012) = refl
  root-readback c (P.inr N.T-t10020) = refl
  root-readback c (P.inr N.T-t10021) = refl
  root-readback c (P.inr N.T-t01001) = refl
  root-readback c (P.inr N.T-t01002) = refl
  root-readback c (P.inr N.T-t01010) = refl
  root-readback c (P.inr N.T-t01012) = refl
  root-readback c (P.inr N.T-t01020) = refl
  root-readback c (P.inr N.T-t01021) = refl
  root-readback c (P.inr N.T-t11001) = refl
  root-readback c (P.inr N.T-t11002) = refl
  root-readback c (P.inr N.T-t11010) = refl
  root-readback c (P.inr N.T-t11012) = refl
  root-readback c (P.inr N.T-t11020) = refl
  root-readback c (P.inr N.T-t11021) = refl
  root-readback c (P.inr N.T-t00101) = refl
  root-readback c (P.inr N.T-t00102) = refl
  root-readback c (P.inr N.T-t00110) = refl
  root-readback c (P.inr N.T-t00112) = refl
  root-readback c (P.inr N.T-t00120) = refl
  root-readback c (P.inr N.T-t00121) = refl
  root-readback c (P.inr N.T-t10101) = refl
  root-readback c (P.inr N.T-t10102) = refl
  root-readback c (P.inr N.T-t10110) = refl
  root-readback c (P.inr N.T-t10112) = refl
  root-readback c (P.inr N.T-t10120) = refl
  root-readback c (P.inr N.T-t10121) = refl
  root-readback c (P.inr N.T-t01101) = refl
  root-readback c (P.inr N.T-t01102) = refl
  root-readback c (P.inr N.T-t01110) = refl
  root-readback c (P.inr N.T-t01112) = refl
  root-readback c (P.inr N.T-t01120) = refl
  root-readback c (P.inr N.T-t01121) = refl
  root-readback c (P.inr N.T-t11101) = refl
  root-readback c (P.inr N.T-t11102) = refl
  root-readback c (P.inr N.T-t11110) = refl
  root-readback c (P.inr N.T-t11112) = refl
  root-readback c (P.inr N.T-t11120) = refl
  root-readback c (P.inr N.T-t11121) = refl
  root-readback (y , u) (P.push (N.T-t00001 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00001) ∙ sym (sphere-meridian (y , u) theta)) j i
  root-readback (y , u) (P.push (N.T-t00002 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00002) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00010 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00010) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00012 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00012) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00020 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00020) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00021 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00021) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10001 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10001) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10002 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10002) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10010 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10010) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10012 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10012) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10020 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10020) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10021 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10021) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01001 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01001) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01002 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01002) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01010 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01010) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01012 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01012) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01020 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01020) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01021 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01021) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11001 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11001) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11002 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11002) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11010 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11010) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11012 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11012) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11020 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11020) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11021 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11021) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00101 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00101) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00102 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00102) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00110 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00110) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00112 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00112) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00120 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00120) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t00121 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t00121) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10101 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10101) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10102 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10102) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10110 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10110) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10112 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10112) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10120 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10120) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t10121 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t10121) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01101 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01101) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01102 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01102) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01110 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01110) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01112 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01112) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01120 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01120) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t01121 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t01121) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11101 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11101) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11102 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11102) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11110 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11110) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11112 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11112) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11120 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11120) ∙ wave-zero y theta) j i
  root-readback (y , u) (P.push (N.T-t11121 , theta) i) j =
    (cong (λ b → CP.wave {Z = Y , y} (if b then u else refl) theta)
      (selector-readback N.T-t11121) ∙ wave-zero y theta) j i

  precompose : Iso (S.Susp C.S¹ → Y) (N.NumericCone → Y)
  Iso.fun precompose h = h ∘ collapse
  Iso.inv precompose h = h ∘ invEq collapse-equiv
  Iso.sec precompose h = funExt λ x → cong h (retEq collapse-equiv x)
  Iso.ret precompose h = funExt λ x → cong h (secEq collapse-equiv x)

  coordinate-equiv : Coefficients ≃ (N.NumericCone → Y)
  coordinate-equiv = root-spike , subst isEquiv (sym comparison) (snd combined)
    where
    combined = compEquiv Spheres.sphere-spike-equiv (isoToEquiv precompose)
    comparison : root-spike ≡ fst combined
    comparison = funExt λ c → funExt λ x → root-readback c x
      ∙ cong (λ h → h (collapse x)) (sym (Spheres.spike-readback c))

