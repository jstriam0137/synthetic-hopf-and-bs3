{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeProjectiveCoordinates where

-- Dual coordinates for Sq³ x and Sq¹ Sq² v. They select a complement
-- to the two classes lost in degree 54 on the projective test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
open import TowerProbe using (iv; ir; x; v)
import ProbeComparisonEntries as C

u48 = ∣ idfun∙ (K 48) ∣₂
u51 = ∣ idfun∙ (K 51) ∣₂

module R where
  module A = Window 47 6
  word : Word
  word = 3 ∷ 3 ∷ []
  value : Word → Bool
  value (5 ∷ 1 ∷ []) = true
  value _ = false
  test : Σ[ χ ∈ A.Test ] A.Acts χ value
  test = A.extend (SingleEMBasis.Window.extend 47 6 (41 , refl)) value
  module E = A.Read (fst test) value (snd test)
  χ = fst test
  abstract
    reads : fst χ (SqRed⁺ 51 3 (SqRed⁺ 48 3 u48)) ≡ true
    reads = cong (fst χ) (sym (transportRefl (SqRed⁺ 51 3 (SqRed⁺ 48 3 u48)))) ∙ E.project word refl
      ∙ E.compute 3 word tt

module V where
  module A = Window 50 3
  word : Word
  word = 1 ∷ 2 ∷ []
  value : Word → Bool
  value (3 ∷ []) = true
  value _ = false
  test : Σ[ χ ∈ A.Test ] A.Acts χ value
  test = A.extend (SingleEMBasis.Window.extend 50 3 (47 , refl)) value
  module E = A.Read (fst test) value (snd test)
  χ = fst test
  abstract
    reads : fst χ (SqRed⁺ 53 1 (SqRed⁺ 51 2 u51)) ≡ true
    reads = cong (fst χ) (sym (transportRefl (SqRed⁺ 53 1 (SqRed⁺ 51 2 u51)))) ∙ E.project word refl
      ∙ E.compute 3 word tt

u = SqRed⁺ 51 3 ∣ x ∣₂
w = SqRed⁺ 53 1 (SqRed⁺ 51 2 ∣ v ∣₂)
r = compGroupHom (coHomHom∙ 54 ir) R.χ
s = compGroupHom (coHomHom∙ 54 iv) V.χ
abstract
  ru : fst r u ≡ true
  ru = cong (fst R.χ) (SqRed⁺-natural 51 3 ir ∣ x ∣₂ ∙ cong (SqRed⁺ 51 3) C.right) ∙ R.reads

  rw : fst r w ≡ false
  rw = cong (fst R.χ) (SqRed⁺-natural 53 1 ir (SqRed⁺ 51 2 ∣ v ∣₂)
    ∙ cong (SqRed⁺ 53 1) (SqRed⁺-natural 51 2 ir ∣ v ∣₂
      ∙ cong (SqRed⁺ 51 2) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
      ∙ pres1 (snd (SqRed⁺Hom 51 2))) ∙ pres1 (snd (SqRed⁺Hom 53 1))) ∙ pres1 (snd R.χ)
  su : fst s u ≡ false
  su = cong (fst V.χ) (SqRed⁺-natural 51 3 iv ∣ x ∣₂ ∙ cong (SqRed⁺ 51 3) C.off
    ∙ pres1 (snd (SqRed⁺Hom 51 3))) ∙ pres1 (snd V.χ)
  sw : fst s w ≡ true
  sw = cong (fst V.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)) ∙ V.reads
