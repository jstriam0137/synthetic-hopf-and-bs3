{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesCubicConeUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int using (abs)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base using (coHomK)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
import JamesCubicTopDisk as Disk
import JamesCubicDiskUnit as Cubic
import ThirdConeCohomology as Cone
open import ThirdJamesBoundary using (module Stage)

same-top : Disk.top ≡ Cone.top-sphere
same-top i north = Disk.top north
same-top i south = Disk.top south
same-top i (merid s j) = Disk.disk-meridian s j

cone-unit : (f : Cone.Top → coHomK 6) → ((w : Stage.𝕁 3) → f (Cone.embed w) ≡ Cubic.γ w)
  → abs (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 5)) ST.∣ f ∘ Cone.top-sphere ∣₂) ≡ 1
cone-unit f h = cong (λ t → abs (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 5)) ST.∣ f ∘ t ∣₂)) (sym same-top)
  ∙ Cubic.disk-unit f h
