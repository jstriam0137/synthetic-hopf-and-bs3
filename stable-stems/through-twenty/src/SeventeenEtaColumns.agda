{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEtaColumns where

-- Compare the two successive η readings and the suspension of a
-- product without expanding the long iterated suspension maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (η; η²; η·η; η²·η; module ηη; module η²η)
open import IndexedSuspension using (same)
open import MuProduct using (module Right)
import EtaSuspensionMarks as M
open ST using (∣_∣₂)

opaque
  square25 : fst (fst (second-stem 25)) (1 , tt) ≡ ∣ η 26 ∘∙ η 27 ∣₂
  square25 = second-stem-at-one 25
    ∙ cong ∣_∣₂ (same 30 28 (η² 25) (Stem.suspend 2 (η² 0) 25) (M.square 25))
    ∙ sym (η·η 25)
    ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 29 28 (ηη.left 25) (η 26) (M.left 25))
      (same 30 29 (ηη.right 25) (η 27) (M.right 25)))

  square27 : fst (fst (second-stem 27)) (1 , tt) ≡ ∣ η 28 ∘∙ η 29 ∣₂
  square27 = second-stem-at-one 27
    ∙ cong ∣_∣₂ (same 32 30 (η² 27) (Stem.suspend 2 (η² 0) 27) (M.square 27))
    ∙ sym (η·η 27)
    ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 31 30 (ηη.left 27) (η 28) (M.left 27))
      (same 32 31 (ηη.right 27) (η 29) (M.right 27)))

  cube : fst (Right.by-η (S₊∙ 27) 26) (fst (fst (second-stem 23)) (1 , tt))
       ≡ pos 12 ℤ[ Stem.G 3 22 ]· fst (fst (third-stem 22)) (1 , tt)
  cube = cong (fst (Right.by-η (S₊∙ 27) 26)) (second-stem-at-one 23)
    ∙ sym three ∙ η²·η 22 ∙ cong (pos 12 ℤ[ Stem.G 3 22 ]·_) (sym (third-stem-at-one 22))
    where
    three : η²η.at 22 ≡ ∣ η² 23 ∘∙ η 26 ∣₂
    three = cong ∣_∣₂ (cong₂ _∘∙_ (same 28 26 (η²η.left 22) (η² 23) (M.left² 22))
      (same 29 28 (η²η.right 22) (η 26) (M.right² 22)))

  commute15 : (x : π' 31 (S₊∙ 15)) →
    ST.map (suspMap {A = S₊∙ 15} 31) (fst (Right.by-η (S₊∙ 15) 28) x) ≡
    fst (Right.by-η (S₊∙ 16) 29) (ST.map (suspMap {A = S₊∙ 15} 30) x)
  commute15 = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong ∣_∣₂ (suspend-composite-at 30 31 g (η 28))

  commute16 : (x : π' 32 (S₊∙ 16)) →
    ST.map (suspMap {A = S₊∙ 16} 32) (fst (Right.by-η (S₊∙ 16) 29) x) ≡
    fst (Right.by-η (S₊∙ 17) 30) (ST.map (suspMap {A = S₊∙ 16} 31) x)
  commute16 = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong ∣_∣₂ (suspend-composite-at 31 32 g (η 29))
