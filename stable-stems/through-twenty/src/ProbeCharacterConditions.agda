{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeCharacterConditions where

-- The calibration uses three characters. Their hypotheses are stated
-- on separate factors so that the comparison does not need to unfold
-- any particular cohomology basis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
open import ProbeCharacter using (χ)
open import ProbeSecondaryClass using (module I; module J₀; Z; left; right; Family; q)
open import TowerProbe using (P; a)

Drops : (X : Pointed₀) (test : χ X) → Type
Drops X test =
  ((z : fst (H X 52)) → fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))) ≡ false) ×
  ((z : fst (H X 53)) → fst test (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false) ×
  ((z : fst (H X 52)) → fst test (SqRed⁺ 52 7 z) ≡ false)

module Drops {X : Pointed₀} {test : χ X} (e : Drops X test) where
  fourth : (z : fst (H X 52)) → fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))) ≡ false
  fourth = fst e
  fifth : (z : fst (H X 53)) → fst test (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false
  fifth = fst (snd e)
  seventh : (z : fst (H X 52)) → fst test (SqRed⁺ 52 7 z) ≡ false
  seventh = (snd (snd e))

Projective : (test : χ P) → Type
Projective test =
  ((z : fst (H P 52)) → z ≡ 0ₕ∙ 52) ×
  ((z : fst (H P 54)) → z ≡ 0ₕ∙ 54) ×
  (fst test (SqRed⁺ 51 8 ∣ a ∣₂) ≡ true) ×
  (fst test (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ a ∣₂)) ≡ true) ×
  (fst test (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ a ∣₂)) ≡ true)

module Projective {test : χ P} (e : Projective test) where
  gap52 : (z : fst (H P 52)) → z ≡ 0ₕ∙ 52
  gap52 = fst e
  gap54 : (z : fst (H P 54)) → z ≡ 0ₕ∙ 54
  gap54 = fst (snd e)
  read8 : fst test (SqRed⁺ 51 8 ∣ a ∣₂) ≡ true
  read8 = fst (snd (snd e))
  read62 : fst test (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ a ∣₂)) ≡ true
  read62 = fst (snd (snd (snd e)))
  read44 : fst test (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ a ∣₂)) ≡ true
  read44 = (snd (snd (snd (snd e))))

u : fst (H (K 51) 51)
u = ∣ idfun∙ (K 51) ∣₂
Second : (test : χ (K 51)) → Type
Second test =
  (fst test (SqRed⁺ 51 8 u) ≡ true) ×
  (fst test (SqRed⁺ 53 6 (SqRed⁺ 51 2 u)) ≡ false) ×
  (fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 u))) ≡ true) ×
  (fst test (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ true) ×
  (Drops (K 51) test)

module Second {test : χ (K 51)} (e : Second test) where
  read8 : fst test (SqRed⁺ 51 8 u) ≡ true
  read8 = fst e
  read62 : fst test (SqRed⁺ 53 6 (SqRed⁺ 51 2 u)) ≡ false
  read62 = fst (snd e)
  read422 : fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 u))) ≡ true
  read422 = fst (snd (snd e))
  read431 : fst test (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ true
  read431 = fst (snd (snd (snd e)))
  drops : Drops (K 51) test
  drops = (snd (snd (snd (snd e))))

Integral : (test : χ I.Z) (whole : χ Z) → Type
Integral test whole =
  ((s : Family) → fst whole (fst (snd s)) ≡ false) ×
  ((t : fst (H (K 51) 59)) → fst whole (coHomFun∙ 59 q t) ≡ false) ×
  ((t : fst (H I.Z 59)) → fst whole (coHomFun∙ 59 right t) ≡ fst test t) ×
  (fst whole (coHomFun∙ 59 left (SqRed⁺ 51 8 ∣ J₀.s ∣₂)) ≡ true) ×
  (fst whole (coHomFun∙ 59 left (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂))) ≡ true) ×
  (fst test (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂))) ≡ false) ×
  (fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)))) ≡ true) ×
  (fst test (SqRed⁺ 47 12 ∣ I.s ∣₂) ≡ false) ×
  (Drops I.Z test)

module Integral {test : χ I.Z} {whole : χ Z} (e : Integral test whole) where
  eliminates : (s : Family) → fst whole (fst (snd s)) ≡ false
  eliminates = fst e
  cancels : (t : fst (H (K 51) 59)) → fst whole (coHomFun∙ 59 q t) ≡ false
  cancels = fst (snd e)
  low : (t : fst (H I.Z 59)) → fst whole (coHomFun∙ 59 right t) ≡ fst test t
  low = fst (snd (snd e))
  eight : fst whole (coHomFun∙ 59 left (SqRed⁺ 51 8 ∣ J₀.s ∣₂)) ≡ true
  eight = fst (snd (snd (snd e)))
  six-two : fst whole (coHomFun∙ 59 left (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂))) ≡ true
  six-two = fst (snd (snd (snd (snd e))))
  six : fst test (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂))) ≡ false
  six = fst (snd (snd (snd (snd (snd e)))))
  four : fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)))) ≡ true
  four = fst (snd (snd (snd (snd (snd (snd e))))))
  twelve : fst test (SqRed⁺ 47 12 ∣ I.s ∣₂) ≡ false
  twelve = fst (snd (snd (snd (snd (snd (snd (snd e)))))))
  drops : Drops I.Z test
  drops = (snd (snd (snd (snd (snd (snd (snd (snd e))))))))
