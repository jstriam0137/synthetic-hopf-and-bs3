{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenStability where

-- Stabilization on the eleventh diagonal. The image of S⁵ in
-- S⁹ splits off canonically, with a single Whitehead summand.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum.Base as Sum using ()
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (imGroup; kerGroup≡)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (image-two-candidates)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import ElevenHighKernel using (A₉; A₁₀; A₁₁; E₉; E₁₀)
open import EleventhDescent using (A; C)
open import NineNu using (from-five; to-stable; wν; separate; nonzero; order; killed; kernel)
open import ZetaImage using (onto-five-eleven; seven-nine; ten-eleven)
open import CyclicStabilization using (module Cyclic)
import ZetaTail
import TwelveHopf
open IsGroupHom

Stable = Stem.G 11 0
stabilize = iterate 15 4 8

abstract
  onto : isSurjective stabilize
  onto = compSurjective (iterate 15 4 6) (iterate 21 10 2) onto-five-eleven TwelveHopf.double

eleven : GroupEquiv A₁₁ Stable
eleven = BijectionIsoToGroupEquiv (bijIso (iterate 21 10 2)
  (λ x p → ZetaTail.eleven-mono x (ElevenHighKernel.Last.descend x p)) TwelveHopf.double)

ten : GroupEquiv A₁₀ Stable
ten = compGroupEquiv ten-eleven eleven

Image = imGroup from-five
include : GroupHom Image A₉
include = fst , makeIsGroupHom λ _ _ → refl
project = compGroupHom include to-stable

private
  module U = GroupStr (snd A₉)
  abstract
    injective : isInjective project
    injective (x , m) z = Σ≡Prop (λ _ → T.squash₁)
      (T.rec (U.is-set _ _) (Sum.rec (λ p → p)
        (λ p → Empty.rec (separate (subst (isInIm from-five) p m)))) (kernel x z))

    surjective : isSurjective project
    surjective x = T.map (λ { (v , p) → (fst from-five v , T.∣ v , refl ∣₁) , p }) (onto x)

    small : Bound 2 (Ker to-stable)
    small l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ to-stable (p i j r) })
      (image-two-candidates (λ (x : Ker to-stable) → fst x) (1π' 20) wν
        (λ x → kernel (fst x) (snd x)) l u)

    dies : isInKer to-stable wν
    dies = cong (fst (iterate 20 9 3)) killed ∙ pres1 (snd (iterate 20 9 3))

  module Split = Cyclic (π'-comm 18 {A = S₊∙ 9}) to-stable 1 wν order dies small (1 , tt)
    tt (λ p → nonzero (sym (U.·IdR wν) ∙ p))

image : GroupEquiv Image Stable
image = BijectionIsoToGroupEquiv (bijIso project injective surjective)

section : GroupHom Stable A₉
section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv image)) include

private
  module Chart = Split.Section section idGroupEquiv (secEq (fst image))

Source = DirProd (ℤGroup/ 2) Stable
nine : GroupEquiv Source A₉
nine = Chart.chart

seven : GroupEquiv Source C
seven = compGroupEquiv nine (invGroupEquiv seven-nine)

abstract
  mark : fst (fst nine) ((1 , tt) , 1π' 24) ≡ wν
  mark = cong (U._· fst section (1π' 24)) (U.·IdR wν) ∙ cong (wν U.·_) (pres1 (snd section)) ∙ U.·IdR _

  lifts : (x : fst Stable) → fst to-stable (fst section x) ≡ x
  lifts = secEq (fst image)

  origin : (x : fst Stable) → isInIm from-five (fst section x)
  origin x = snd (invEq (fst image) x)
