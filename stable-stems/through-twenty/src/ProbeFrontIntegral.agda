{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontIntegral where

-- Separate y = Sq¹v from v. The comparison with the integral equation
-- is made before this substitution, so a change of comparison cannot
-- add a free Sq³v.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

import LoopFamilyReadout as F
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import Cubical.Foundations.Isomorphism using (Iso)
open import TowerProbe using (G; v; x)
open import TowerProbeIntegral using (module I)
open import ProbeCupChoice using (chosen; agrees)
import ProbeAdem
open import ProbeIntegralEquation using (module Addition; module Given) renaming (module E to Bock)
open import SteenrodOnClasses using (first-word)
open import ChosenProbe using (c)
open import ProbeFrontIdentity using (part)

Z = Product∙ G (K 52)
base : Z →∙ G
base = fst , refl
y : Z →∙ K 52
y = snd , refl

erase : G →∙ G
erase = (λ u → fst u , pt (K 51) , snd (snd u)) , refl
sub : G →∙ Z
sub = (λ g → fst erase g , fst (Sq⁺∙ 51 1 ∘∙ v) g) , (λ i → pt G , snd (Sq⁺∙ 51 1 ∘∙ v) i)

module R = Given chosen using (right; reads-right)
b : Z →∙ K 54
b = Sq⁺∙ 52 2 ∘∙ y
integral : Z →∙ I.Z
integral = Addition.sum (Bock.β ∘∙ b) (R.right ∘∙ base)

private
  module A = At (K 54) using (module R)
  ι : fst (H (K 54) 54)
  ι = ∣ idfun∙ (K 54) ∣₂
  module V = AbGroupStr (snd (H Z 55))
  abstract
    reads : ∣ I.s ∘∙ Bock.β ∣₂ ≡ SqRed⁺ 54 1 ι
    reads = Bock.reads ∙ A.R.faithful 55 _ _
      (first-word {X = K 54} {n = 54} ι ∙ sym (A.R.square 54 1 ι))

    left : ∣ I.s ∘∙ (Bock.β ∘∙ b) ∣₂ ≡ SqRed⁺ 52 3 ∣ y ∣₂
    left = cong ∣_∣₂ (sym (∘∙-assoc I.s Bock.β b)) ∙ cong (coHomFun∙ 55 b) reads
      ∙ SqRed⁺-natural 54 1 b ι ∙ cong (SqRed⁺ 54 1) (cong ∣_∣₂ (∘∙-idʳ b))
      ∙ ProbeAdem.Front.third Z ∣ y ∣₂

    right : ∣ I.s ∘∙ (R.right ∘∙ base) ∣₂ ≡ SqRed⁺ 51 4 ∣ x ∘∙ base ∣₂
    right = cong ∣_∣₂ (sym (∘∙-assoc I.s R.right base))
      ∙ cong (coHomFun∙ 55 base) (T.rec (squash₂ ∣ I.s ∘∙ R.right ∣₂ (SqRed⁺ 51 4 ∣ x ∣₂))
        R.reads-right (Iso.fun ST.PathIdTrunc₀Iso agrees))
      ∙ SqRed⁺-natural 51 4 base ∣ x ∣₂

    both : ∣ I.s ∘∙ integral ∣₂ ≡ SqRed⁺ 52 3 ∣ y ∣₂ V.+ SqRed⁺ 51 4 ∣ x ∘∙ base ∣₂
    both = Addition.reads (Bock.β ∘∙ b) (R.right ∘∙ base) ∙ cong₂ V._+_ left right

Bridge = (z : typ Z) → part (fst x (fst z)) (snd z) ≡ fst I.s (fst integral z)
specialize : Bridge → (g : typ G) → part (fst x g) (Sq⁺ 51 1 (fst v g)) ≡ fst I.s (fst c g)
specialize h g = h (fst sub g)
abstract
  possible : T.∥ Bridge ∥₁
  possible = T.map (λ e z → cong (λ j → fst j z) (sym e)) (Iso.fun ST.PathIdTrunc₀Iso both)
