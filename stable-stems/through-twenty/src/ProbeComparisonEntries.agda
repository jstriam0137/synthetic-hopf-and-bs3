{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonEntries where

-- Restrictions of the comparison coordinates to the elementary axes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion; right-inclusion)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import ProbeComparisonColumns using (j; l; m)
open import TowerProbeComparison using (X; q; g; c; module I)
open import TowerProbe using (P; G; p; x; v; r; a; ip; iv; ir)
open IsGroupHom

iG = left-inclusion G I.Z
ic = right-inclusion G I.Z
jv = iG ∘∙ iv
jr = iG ∘∙ ir
jp = iG ∘∙ ip
χ = I.s ∘∙ c
α = x ∘∙ g
ν = v ∘∙ g

ι : (d : ℕ) → fst (H (K d) d)
ι d = ∣ idfun∙ (K d) ∣₂

here : {W : Pointed₀} (d : ℕ) (u : W →∙ K d) → coHomFun∙ {G = ℤ/2} d u (ι d) ≡ ∣ u ∣₂
here d u = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d) refl)

private
  module A (W : Pointed₀) (d : ℕ) = AbGroupStr (snd (H W d))

abstract
  third : ∣ j ∘∙ q ∣₂ ≡ ∣ α ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ χ ∣₂
  third = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

  fifth : ∣ l ∘∙ q ∣₂ ≡ SqRed⁺ 51 2 ∣ ν ∣₂ +ₕ∙ SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ χ ∣₂)
  fifth = same ∙ A.+IdL X 53 _
    where
    same : ∣ l ∘∙ q ∣₂ ≡ 0ₕ∙ 53 +ₕ∙ (SqRed⁺ 51 2 ∣ ν ∣₂ +ₕ∙ SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ χ ∣₂))
    same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)

  sixth : ∣ m ∘∙ q ∣₂ ≡ SqRed⁺ 47 12 ∣ χ ∣₂
  sixth = same ∙ A.+Assoc X 59 y y z
    ∙ cong (_+ₕ∙ z) (At.red-two X 59 y) ∙ A.+IdL X 59 z
    where
    y : fst (H X 59)
    y = SqRed⁺ 51 8 ∣ ν ∣₂
    z : fst (H X 59)
    z = SqRed⁺ 47 12 ∣ χ ∣₂
    same : ∣ m ∘∙ q ∣₂ ≡ y +ₕ∙ (y +ₕ∙ z)
    same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

  base : ∣ x ∣₂ ≡ ∣ a ∘∙ p ∣₂ +ₕ∙ SqRed⁺ 48 3 ∣ r ∣₂
  base = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

  off : ∣ x ∘∙ iv ∣₂ ≡ 0ₕ∙ 51
  off = cong ∣_∣₂ (constantPointed≡ (x ∘∙ iv) (funExt λ _ → snd x))

  main : ∣ x ∘∙ ip ∣₂ ≡ ∣ a ∣₂
  main = compare ∙ cong (∣ a ∣₂ +ₕ∙_) zero ∙ A.+IdR P 51 _
    where
    compare : ∣ x ∘∙ ip ∣₂ ≡ ∣ a ∣₂ +ₕ∙ SqRed⁺ 48 3 ∣ const∙ P (K 48) ∣₂
    compare = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)
    zero : SqRed⁺ 48 3 ∣ const∙ P (K 48) ∣₂ ≡ 0ₕ∙ 51
    zero = pres1 (snd (SqRed⁺Hom {A = P} 48 3))

  right : ∣ x ∘∙ ir ∣₂ ≡ SqRed⁺ 48 3 (ι 48)
  right = compare ∙ cong (_+ₕ∙ SqRed⁺ 48 3 (ι 48)) zero ∙ A.+IdL (K 48) 51 _
    where
    compare : ∣ x ∘∙ ir ∣₂ ≡ ∣ a ∘∙ (p ∘∙ ir) ∣₂ +ₕ∙ SqRed⁺ 48 3 (ι 48)
    compare = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)
    zero : ∣ a ∘∙ (p ∘∙ ir) ∣₂ ≡ 0ₕ∙ 51
    zero = cong ∣_∣₂ (constantPointed≡ (a ∘∙ (p ∘∙ ir)) (funExt λ _ → snd a))

  misses : ∣ j ∘∙ (q ∘∙ jv) ∣₂ ≡ 0ₕ∙ 51
  misses = cong ∣_∣₂ (constantPointed≡ (j ∘∙ (q ∘∙ jv)) (funExt λ _ → snd (j ∘∙ q)))

  r-column : coHomFun∙ {G = ℤ/2} 51 (j ∘∙ (q ∘∙ jr)) (ι 51) ≡ SqRed⁺ 48 3 (ι 48)
  r-column = same ∙ cong (∣ x ∘∙ ir ∣₂ +ₕ∙_) zero ∙ A.+IdR (K 48) 51 _ ∙ right
    where
    same : coHomFun∙ {G = ℤ/2} 51 (j ∘∙ (q ∘∙ jr)) (ι 51)
      ≡ ∣ x ∘∙ ir ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ χ ∘∙ jr ∣₂
    same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)
    zero : SqRed⁺ 47 4 ∣ χ ∘∙ jr ∣₂ ≡ 0ₕ∙ 51
    zero = cong (SqRed⁺ 47 4) (cong ∣_∣₂
      (constantPointed≡ (χ ∘∙ jr) (funExt λ _ → snd χ))) ∙ pres1 (snd (SqRed⁺Hom {A = K 48} 47 4))

  v-column : coHomFun∙ {G = ℤ/2} 53 (l ∘∙ (q ∘∙ jv)) (ι 53) ≡ SqRed⁺ 51 2 (ι 51)
  v-column = same ∙ A.+IdL (K 51) 53 _ ∙ cong (SqRed⁺ 51 2 (ι 51) +ₕ∙_) zero ∙ A.+IdR (K 51) 53 _
    where
    same : coHomFun∙ {G = ℤ/2} 53 (l ∘∙ (q ∘∙ jv)) (ι 53)
      ≡ 0ₕ∙ 53 +ₕ∙ (SqRed⁺ 51 2 (ι 51) +ₕ∙ SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ χ ∘∙ jv ∣₂))
    same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)
    zero : SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ χ ∘∙ jv ∣₂) ≡ 0ₕ∙ 53
    zero = cong (SqRed⁺ 49 4) (cong (SqRed⁺ 47 2) (cong ∣_∣₂
      (constantPointed≡ (χ ∘∙ jv) (funExt λ _ → snd χ))) ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 47 2)))
      ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 49 4))
