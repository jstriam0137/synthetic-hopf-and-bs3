{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeJointLift where

-- The calibration restricted to the two integral variables agrees with
-- the character obtained from the two projective tests. Thus it sees
-- neither a primary relation nor the special secondary class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (false)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
open import ProbeCharacter using (χ; map; module Read; module B)
open import ProbeCharacterConditions using (Projective; Second; Integral)
open import TowerProbe using (P)
open import TowerProbeComparison using (X; module I; g; c)
open import ProbeComparisonEntries using (α; ν; main; iG; ic; ι) renaming (χ to letter)
open import ProbeSecondaryClass using (Z; module J₀; left; right; Family) renaming (q to q₀)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

import ProbeJointCharacter

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import ProbeComparisonColumns using (j)
open import ProbeComparisonEntries using (third)
open import ProbeComparisonBasis using (module Eight)
import ProbeMiddleAxis as Middle
import ProbeJointWords
import ProbeComparisonProduct as Product
import StableReduction
open import TowerProbeComparison using (pair; q)

axis : Middle.Integral → X →∙ Z
axis t = pair (fst t ∘∙ g) c

abstract
  commutes : (t : Middle.Integral) → T.∥ j ∘∙ q ≡ q₀ ∘∙ axis t ∥₁
  commutes (h , e) = Iso.fun ST.PathIdTrunc₀Iso (third ∙ cong (_+ₕ∙ SqRed⁺ 47 4 ∣ letter ∣₂)
    (cong (coHomFun∙ {G = ℤ/2} 51 g) (sym e)) ∙ sym same)
    where
    same : ∣ q₀ ∘∙ axis (h , e) ∣₂ ≡ coHomFun∙ {G = ℤ/2} 51 g ∣ J₀.s ∘∙ h ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ letter ∣₂
    same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

private
  module R = StableReduction.At 49 59 (40 , refl) (40 , refl) using (generates)
  module F = Exact.Functor ℤ/2 59 using (compose)
  module S = Product.Split 59 (21 , refl) {J₀.Z} {I.Z} (isConnectedSubtr 42 10 (isConnectedKn 50))
    (isConnectedSubtr 42 6 (isConnectedKn 46)) using (combine; l; r)

module Left (gen : Eight.Basis.Generate) (f h : χ J₀.Z)
  (eq₈ : fst f (SqRed⁺ 51 8 ∣ J₀.s ∣₂) ≡ fst h (SqRed⁺ 51 8 ∣ J₀.s ∣₂))
  (eq₆₂ : fst f (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂)) ≡
          fst h (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂))) where
  private
    α₀ = coHomFun∙ {G = ℤ/2} 59 J₀.s

    abstract
      read8 : α₀ (Eight.point (8 ∷ [])) ≡ SqRed⁺ 51 8 ∣ J₀.s ∣₂
      read8 = cong α₀ Eight.w8 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      read62 : α₀ (Eight.point (6 ∷ 2 ∷ [])) ≡ SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂)
      read62 = cong α₀ Eight.w62 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      read71 : α₀ (Eight.point (7 ∷ 1 ∷ [])) ≡ 0ₕ∙ 59
      read71 = cong α₀ Eight.w71 ∙ SqRed⁺-natural 52 7 J₀.s (SqRed⁺ 51 1 Eight.u)
        ∙ cong (SqRed⁺ 52 7) (J₀.gap _) ∙ pres1 (snd (SqRed⁺Hom {A = J₀.Z} 52 7))

      read521 : α₀ (Eight.point (5 ∷ 2 ∷ 1 ∷ [])) ≡ 0ₕ∙ 59
      read521 = cong α₀ Eight.w521 ∙ SqRed⁺-natural 54 5 J₀.s (SqRed⁺ 52 2 (SqRed⁺ 51 1 Eight.u))
        ∙ cong (SqRed⁺ 54 5) (SqRed⁺-natural 52 2 J₀.s (SqRed⁺ 51 1 Eight.u)
          ∙ cong (SqRed⁺ 52 2) (J₀.gap _) ∙ pres1 (snd (SqRed⁺Hom {A = J₀.Z} 52 2)))
        ∙ pres1 (snd (SqRed⁺Hom {A = J₀.Z} 54 5))

      equal : (z : fst (H (K 51) 59)) → fst f (α₀ z) ≡ fst h (α₀ z)
      equal = Eight.unique gen (map J₀.s f) (map J₀.s h)
        ((cong (fst f) read521 ∙ pres1 (snd f) ∙ sym (pres1 (snd h)) ∙ cong (fst h) (sym read521)) ,
        (cong (fst f) read62 ∙ eq₆₂ ∙ cong (fst h) (sym read62)) ,
        (cong (fst f) read71 ∙ pres1 (snd f) ∙ sym (pres1 (snd h)) ∙ cong (fst h) (sym read71)) ,
        (cong (fst f) read8 ∙ eq₈ ∙ cong (fst h) (sym read8)) , tt)

  abstract
    reads : (z : fst (H J₀.Z 59)) → fst f z ≡ fst h z
    reads z = T.rec (B.is-set _ _) (λ { (v , t) → cong (fst f) (sym t) ∙ equal v
      ∙ cong (fst h) t }) (R.generates z)

module On (p : χ P) (h : χ (K 51)) (i : χ I.Z) (whole : χ Z)
  (pa : Projective p) (ha : Second h) (ia : Integral i whole)
  (gen : Eight.Basis.Generate) (t : Middle.Integral) where

  private
    module J = ProbeJointCharacter.With p h i using (low; test)
    module W = ProbeJointWords.On p h i whole pa ha ia using (x62; x8)
    module N = Integral {i} {whole} ia using (cancels; eight; eliminates; low; six-two)
    f = map (axis t) J.test

    abstract
      value : coHomFun∙ {G = ℤ/2} 51 (axis t) (coHomFun∙ 51 left ∣ J₀.s ∣₂) ≡ ∣ α ∣₂
      value = same ∙ cong (coHomFun∙ {G = ℤ/2} 51 g) (snd t)
        where
        same : coHomFun∙ {G = ℤ/2} 51 (axis t) (coHomFun∙ 51 left ∣ J₀.s ∣₂) ≡
          coHomFun∙ {G = ℤ/2} 51 g ∣ J₀.s ∘∙ fst t ∣₂
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

      read8 : fst f (coHomFun∙ 59 left (SqRed⁺ 51 8 ∣ J₀.s ∣₂)) ≡
        fst whole (coHomFun∙ 59 left (SqRed⁺ 51 8 ∣ J₀.s ∣₂))
      read8 = cong (fst J.test) (same ∙ cong (SqRed⁺ 51 8) value) ∙ W.x8 ∙ sym N.eight
        where
        same : coHomFun∙ {G = ℤ/2} 59 (axis t) (coHomFun∙ 59 left (SqRed⁺ 51 8 ∣ J₀.s ∣₂)) ≡
          SqRed⁺ 51 8 (coHomFun∙ 51 (axis t) (coHomFun∙ 51 left ∣ J₀.s ∣₂))
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      read62 : fst f (coHomFun∙ 59 left (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂))) ≡
        fst whole (coHomFun∙ 59 left (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂)))
      read62 = cong (fst J.test) (same ∙ cong (λ z → SqRed⁺ 53 6 (SqRed⁺ 51 2 z)) value)
        ∙ W.x62 ∙ sym N.six-two
        where
        same : coHomFun∙ {G = ℤ/2} 59 (axis t) (coHomFun∙ 59 left (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂))) ≡
          SqRed⁺ 53 6 (SqRed⁺ 51 2 (coHomFun∙ 51 (axis t) (coHomFun∙ 51 left ∣ J₀.s ∣₂)))
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      on-right : (v : fst (H I.Z 59)) → fst f (coHomFun∙ 59 right v) ≡ fst whole (coHomFun∙ 59 right v)
      on-right v = Read.along (axis t) J.test right c (λ _ → refl) v ∙ J.low v ∙ sym (N.low v)

    module Compare = Left gen (map left f) (map left whole) read8 read62 using (reads)

  abstract
    reads : (z : fst (H Z 59)) → fst J.test (coHomFun∙ 59 (axis t) z) ≡ fst whole z
    reads z = cong (fst f) (S.combine z)
      ∙ pres· (snd f) (coHomFun∙ 59 left (coHomFun∙ 59 S.l z)) (coHomFun∙ 59 right (coHomFun∙ 59 S.r z))
      ∙ cong₂ B._+_ (Compare.reads (coHomFun∙ 59 S.l z)) (on-right (coHomFun∙ 59 S.r z))
      ∙ sym (pres· (snd whole) (coHomFun∙ 59 left (coHomFun∙ 59 S.l z)) (coHomFun∙ 59 right (coHomFun∙ 59 S.r z)))
      ∙ cong (fst whole) (sym (S.combine z))

    third-zero : (z : fst (H (K 51) 59)) →
      fst J.test (coHomFun∙ 59 q (coHomFun∙ 59 j z)) ≡ false
    third-zero z = T.rec (B.is-set _ _) (λ e → cong (fst J.test)
      (F.compose q j z ∙ cong (λ u → coHomFun∙ {G = ℤ/2} 59 u z) e ∙ sym (F.compose (axis t) q₀ z))
      ∙ reads (coHomFun∙ 59 q₀ z) ∙ N.cancels z) (commutes t)

    secondary : (s : Family) → fst J.test (coHomFun∙ 59 (axis t) (fst (snd s))) ≡ false
    secondary s = reads (fst (snd s)) ∙ N.eliminates s
