{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericDiskLabels where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.Data.Sum as Sum
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.NumericPresentation as N
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells
open import SyntheticGeometry.BS3.Cellular.SelectedConeCells

data DiskTriangle : Type where
  D-t00002 D-t00010 D-t00012 D-t00020 D-t00021 D-t10001 D-t10002 D-t10010 D-t10012 D-t10020 D-t10021 D-t01001 D-t01002 D-t01010 D-t01012 D-t01020 D-t01021 D-t11001 D-t11002 D-t11010 D-t11012 D-t11020 D-t11021 D-t00101 D-t00102 D-t00110 D-t00112 D-t00120 D-t00121 D-t10101 D-t10102 D-t10110 D-t10112 D-t10120 D-t10121 D-t01101 D-t01102 D-t01110 D-t01112 D-t01120 D-t01121 D-t11101 D-t11102 D-t11110 D-t11112 D-t11120 D-t11121 : DiskTriangle

disk-label : DiskTriangle → N.Triangle
disk-label D-t00002 = N.T-t00002
disk-label D-t00010 = N.T-t00010
disk-label D-t00012 = N.T-t00012
disk-label D-t00020 = N.T-t00020
disk-label D-t00021 = N.T-t00021
disk-label D-t10001 = N.T-t10001
disk-label D-t10002 = N.T-t10002
disk-label D-t10010 = N.T-t10010
disk-label D-t10012 = N.T-t10012
disk-label D-t10020 = N.T-t10020
disk-label D-t10021 = N.T-t10021
disk-label D-t01001 = N.T-t01001
disk-label D-t01002 = N.T-t01002
disk-label D-t01010 = N.T-t01010
disk-label D-t01012 = N.T-t01012
disk-label D-t01020 = N.T-t01020
disk-label D-t01021 = N.T-t01021
disk-label D-t11001 = N.T-t11001
disk-label D-t11002 = N.T-t11002
disk-label D-t11010 = N.T-t11010
disk-label D-t11012 = N.T-t11012
disk-label D-t11020 = N.T-t11020
disk-label D-t11021 = N.T-t11021
disk-label D-t00101 = N.T-t00101
disk-label D-t00102 = N.T-t00102
disk-label D-t00110 = N.T-t00110
disk-label D-t00112 = N.T-t00112
disk-label D-t00120 = N.T-t00120
disk-label D-t00121 = N.T-t00121
disk-label D-t10101 = N.T-t10101
disk-label D-t10102 = N.T-t10102
disk-label D-t10110 = N.T-t10110
disk-label D-t10112 = N.T-t10112
disk-label D-t10120 = N.T-t10120
disk-label D-t10121 = N.T-t10121
disk-label D-t01101 = N.T-t01101
disk-label D-t01102 = N.T-t01102
disk-label D-t01110 = N.T-t01110
disk-label D-t01112 = N.T-t01112
disk-label D-t01120 = N.T-t01120
disk-label D-t01121 = N.T-t01121
disk-label D-t11101 = N.T-t11101
disk-label D-t11102 = N.T-t11102
disk-label D-t11110 = N.T-t11110
disk-label D-t11112 = N.T-t11112
disk-label D-t11120 = N.T-t11120
disk-label D-t11121 = N.T-t11121

split-label : N.Triangle → DiskTriangle Sum.⊎ Unit
split-label N.T-t00002 = Sum.inl D-t00002
split-label N.T-t00010 = Sum.inl D-t00010
split-label N.T-t00012 = Sum.inl D-t00012
split-label N.T-t00020 = Sum.inl D-t00020
split-label N.T-t00021 = Sum.inl D-t00021
split-label N.T-t10001 = Sum.inl D-t10001
split-label N.T-t10002 = Sum.inl D-t10002
split-label N.T-t10010 = Sum.inl D-t10010
split-label N.T-t10012 = Sum.inl D-t10012
split-label N.T-t10020 = Sum.inl D-t10020
split-label N.T-t10021 = Sum.inl D-t10021
split-label N.T-t01001 = Sum.inl D-t01001
split-label N.T-t01002 = Sum.inl D-t01002
split-label N.T-t01010 = Sum.inl D-t01010
split-label N.T-t01012 = Sum.inl D-t01012
split-label N.T-t01020 = Sum.inl D-t01020
split-label N.T-t01021 = Sum.inl D-t01021
split-label N.T-t11001 = Sum.inl D-t11001
split-label N.T-t11002 = Sum.inl D-t11002
split-label N.T-t11010 = Sum.inl D-t11010
split-label N.T-t11012 = Sum.inl D-t11012
split-label N.T-t11020 = Sum.inl D-t11020
split-label N.T-t11021 = Sum.inl D-t11021
split-label N.T-t00101 = Sum.inl D-t00101
split-label N.T-t00102 = Sum.inl D-t00102
split-label N.T-t00110 = Sum.inl D-t00110
split-label N.T-t00112 = Sum.inl D-t00112
split-label N.T-t00120 = Sum.inl D-t00120
split-label N.T-t00121 = Sum.inl D-t00121
split-label N.T-t10101 = Sum.inl D-t10101
split-label N.T-t10102 = Sum.inl D-t10102
split-label N.T-t10110 = Sum.inl D-t10110
split-label N.T-t10112 = Sum.inl D-t10112
split-label N.T-t10120 = Sum.inl D-t10120
split-label N.T-t10121 = Sum.inl D-t10121
split-label N.T-t01101 = Sum.inl D-t01101
split-label N.T-t01102 = Sum.inl D-t01102
split-label N.T-t01110 = Sum.inl D-t01110
split-label N.T-t01112 = Sum.inl D-t01112
split-label N.T-t01120 = Sum.inl D-t01120
split-label N.T-t01121 = Sum.inl D-t01121
split-label N.T-t11101 = Sum.inl D-t11101
split-label N.T-t11102 = Sum.inl D-t11102
split-label N.T-t11110 = Sum.inl D-t11110
split-label N.T-t11112 = Sum.inl D-t11112
split-label N.T-t11120 = Sum.inl D-t11120
split-label N.T-t11121 = Sum.inl D-t11121
split-label N.T-t00001 = Sum.inr tt

join-label : DiskTriangle Sum.⊎ Unit → N.Triangle
join-label (Sum.inl d) = disk-label d
join-label (Sum.inr _) = N.T-t00001

split-section : (x : DiskTriangle Sum.⊎ Unit) → split-label (join-label x) ≡ x
split-section (Sum.inl D-t00002) = refl
split-section (Sum.inl D-t00010) = refl
split-section (Sum.inl D-t00012) = refl
split-section (Sum.inl D-t00020) = refl
split-section (Sum.inl D-t00021) = refl
split-section (Sum.inl D-t10001) = refl
split-section (Sum.inl D-t10002) = refl
split-section (Sum.inl D-t10010) = refl
split-section (Sum.inl D-t10012) = refl
split-section (Sum.inl D-t10020) = refl
split-section (Sum.inl D-t10021) = refl
split-section (Sum.inl D-t01001) = refl
split-section (Sum.inl D-t01002) = refl
split-section (Sum.inl D-t01010) = refl
split-section (Sum.inl D-t01012) = refl
split-section (Sum.inl D-t01020) = refl
split-section (Sum.inl D-t01021) = refl
split-section (Sum.inl D-t11001) = refl
split-section (Sum.inl D-t11002) = refl
split-section (Sum.inl D-t11010) = refl
split-section (Sum.inl D-t11012) = refl
split-section (Sum.inl D-t11020) = refl
split-section (Sum.inl D-t11021) = refl
split-section (Sum.inl D-t00101) = refl
split-section (Sum.inl D-t00102) = refl
split-section (Sum.inl D-t00110) = refl
split-section (Sum.inl D-t00112) = refl
split-section (Sum.inl D-t00120) = refl
split-section (Sum.inl D-t00121) = refl
split-section (Sum.inl D-t10101) = refl
split-section (Sum.inl D-t10102) = refl
split-section (Sum.inl D-t10110) = refl
split-section (Sum.inl D-t10112) = refl
split-section (Sum.inl D-t10120) = refl
split-section (Sum.inl D-t10121) = refl
split-section (Sum.inl D-t01101) = refl
split-section (Sum.inl D-t01102) = refl
split-section (Sum.inl D-t01110) = refl
split-section (Sum.inl D-t01112) = refl
split-section (Sum.inl D-t01120) = refl
split-section (Sum.inl D-t01121) = refl
split-section (Sum.inl D-t11101) = refl
split-section (Sum.inl D-t11102) = refl
split-section (Sum.inl D-t11110) = refl
split-section (Sum.inl D-t11112) = refl
split-section (Sum.inl D-t11120) = refl
split-section (Sum.inl D-t11121) = refl
split-section (Sum.inr tt) = refl

split-retraction : (t : N.Triangle) → join-label (split-label t) ≡ t
split-retraction N.T-t00002 = refl
split-retraction N.T-t00010 = refl
split-retraction N.T-t00012 = refl
split-retraction N.T-t00020 = refl
split-retraction N.T-t00021 = refl
split-retraction N.T-t10001 = refl
split-retraction N.T-t10002 = refl
split-retraction N.T-t10010 = refl
split-retraction N.T-t10012 = refl
split-retraction N.T-t10020 = refl
split-retraction N.T-t10021 = refl
split-retraction N.T-t01001 = refl
split-retraction N.T-t01002 = refl
split-retraction N.T-t01010 = refl
split-retraction N.T-t01012 = refl
split-retraction N.T-t01020 = refl
split-retraction N.T-t01021 = refl
split-retraction N.T-t11001 = refl
split-retraction N.T-t11002 = refl
split-retraction N.T-t11010 = refl
split-retraction N.T-t11012 = refl
split-retraction N.T-t11020 = refl
split-retraction N.T-t11021 = refl
split-retraction N.T-t00101 = refl
split-retraction N.T-t00102 = refl
split-retraction N.T-t00110 = refl
split-retraction N.T-t00112 = refl
split-retraction N.T-t00120 = refl
split-retraction N.T-t00121 = refl
split-retraction N.T-t10101 = refl
split-retraction N.T-t10102 = refl
split-retraction N.T-t10110 = refl
split-retraction N.T-t10112 = refl
split-retraction N.T-t10120 = refl
split-retraction N.T-t10121 = refl
split-retraction N.T-t01101 = refl
split-retraction N.T-t01102 = refl
split-retraction N.T-t01110 = refl
split-retraction N.T-t01112 = refl
split-retraction N.T-t01120 = refl
split-retraction N.T-t01121 = refl
split-retraction N.T-t11101 = refl
split-retraction N.T-t11102 = refl
split-retraction N.T-t11110 = refl
split-retraction N.T-t11112 = refl
split-retraction N.T-t11120 = refl
split-retraction N.T-t11121 = refl
split-retraction N.T-t00001 = refl

split-equiv : N.Triangle ≃ (DiskTriangle Sum.⊎ Unit)
split-equiv = isoToEquiv (iso split-label join-label split-section split-retraction)

module Disk = Selected N.presentation DiskTriangle disk-label

NumericDisk : Type
NumericDisk = Disk.Realization

disk-root : NumericDisk
disk-root = Pushout.inl (P.point N.V-v00)
