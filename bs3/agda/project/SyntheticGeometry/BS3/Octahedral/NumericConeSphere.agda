{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericConeSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.S1.Base as Circle
import Cubical.HITs.Pushout.Base as Pushout
open import Cubical.HITs.Pushout.Properties using (pushoutEquiv)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.NumericPresentation as N
open import SyntheticGeometry.BS3.Cellular.AttachLastCell
open import SyntheticGeometry.BS3.Octahedral.NumericDiskLabels
open import SyntheticGeometry.BS3.Octahedral.NumericConeDisk

last-boundary : Circle.S¹ → P.Graph N.presentation
last-boundary z = P.boundary-map N.presentation (N.T-t00001 , z)

module S = Split (P.Graph N.presentation) DiskTriangle Circle.S¹ Disk.boundary-map last-boundary

split-boundary : (t : N.Triangle) (z : Circle.S¹)
  → P.boundary-map N.presentation (t , z) ≡ S.full-boundary (split-label t , z)
split-boundary N.T-t00002 z = refl
split-boundary N.T-t00010 z = refl
split-boundary N.T-t00012 z = refl
split-boundary N.T-t00020 z = refl
split-boundary N.T-t00021 z = refl
split-boundary N.T-t10001 z = refl
split-boundary N.T-t10002 z = refl
split-boundary N.T-t10010 z = refl
split-boundary N.T-t10012 z = refl
split-boundary N.T-t10020 z = refl
split-boundary N.T-t10021 z = refl
split-boundary N.T-t01001 z = refl
split-boundary N.T-t01002 z = refl
split-boundary N.T-t01010 z = refl
split-boundary N.T-t01012 z = refl
split-boundary N.T-t01020 z = refl
split-boundary N.T-t01021 z = refl
split-boundary N.T-t11001 z = refl
split-boundary N.T-t11002 z = refl
split-boundary N.T-t11010 z = refl
split-boundary N.T-t11012 z = refl
split-boundary N.T-t11020 z = refl
split-boundary N.T-t11021 z = refl
split-boundary N.T-t00101 z = refl
split-boundary N.T-t00102 z = refl
split-boundary N.T-t00110 z = refl
split-boundary N.T-t00112 z = refl
split-boundary N.T-t00120 z = refl
split-boundary N.T-t00121 z = refl
split-boundary N.T-t10101 z = refl
split-boundary N.T-t10102 z = refl
split-boundary N.T-t10110 z = refl
split-boundary N.T-t10112 z = refl
split-boundary N.T-t10120 z = refl
split-boundary N.T-t10121 z = refl
split-boundary N.T-t01101 z = refl
split-boundary N.T-t01102 z = refl
split-boundary N.T-t01110 z = refl
split-boundary N.T-t01112 z = refl
split-boundary N.T-t01120 z = refl
split-boundary N.T-t01121 z = refl
split-boundary N.T-t11101 z = refl
split-boundary N.T-t11102 z = refl
split-boundary N.T-t11110 z = refl
split-boundary N.T-t11112 z = refl
split-boundary N.T-t11120 z = refl
split-boundary N.T-t11121 z = refl
split-boundary N.T-t00001 z = refl

reindex-chambers : N.NumericCone ≃ S.Full
reindex-chambers = pushoutEquiv (P.boundary-map N.presentation) fst S.full-boundary fst
  (Σ-cong-equiv-fst {B = λ _ → Circle.S¹} split-equiv)
  (idEquiv (P.Graph N.presentation)) split-equiv
  (funExt λ { (t , z) → split-boundary t z }) refl

collapse-disk : S.Attached ≃ Pushout.PushoutSusp Circle.S¹
collapse-disk = pushoutEquiv S.attached-boundary (λ _ → tt) (λ _ → tt) (λ _ → tt)
  (idEquiv Circle.S¹) disk-unit (idEquiv Unit) refl refl

-- This is a closed recognition theorem for the actual original
-- graph/cone realization, with the original distinguished chamber.
numeric-cone-sphere : N.NumericCone ≃ S₊ 2
numeric-cone-sphere = compEquiv reindex-chambers
  (compEquiv S.split-equiv (compEquiv collapse-disk Pushout.PushoutSusp≃Susp))

numeric-cone-sphere-pointed :
  (N.NumericCone , Pushout.inl (P.point N.V-v00)) ≃∙ S₊∙ 2
numeric-cone-sphere-pointed = numeric-cone-sphere , refl
