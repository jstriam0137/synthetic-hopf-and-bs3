{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemEightFiltration where

-- An unconditional finite bound in the eighth stem. The last section
-- states the remaining sufficient hypothesis separately.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
open import SuspendedClasses using (pointed)
open import StemEightBound public using (A₃; A₉; sixfold; ImageTwo; Klein)
import StemEightBound
import CellImage as C
import LoopTen
import TenToEight
import FiniteStem
import JamesTest
import OddKernel

A₁₀ = π'Gr 17 (S₊∙ 10)

module On (e : Enhanced) where
  private
    module F = LoopTen.For (Enhanced.t e)
    module D = TenToEight.On (Enhanced.t e)
  open D public using (X₈)

  read : X₈ → L
  read = F.proj ∘ D.j

  evaluate : C.Σ⁷ X₈ →∙ C.Y
  evaluate = up 6 (LoopTen.adj read) , refl

  abstract
    represent : LoopTen.Represents read
    represent x = T.rec T.squash₁ (λ { (v , q) → T.map
      (λ { (u , p) → u , cong (Sphere.value 9) (cong (F.proj ∘_) p) ∙ q })
      (D.compress v) }) (F.represent x)

    compare : (y : S₊ 10 → X₈) →
      fst (π'∘∙Hom 16 evaluate) ∣ up 7 y , refl ∣₂ ≡ fst sixfold (Sphere.value 9 (read ∘ y))
    compare y = pointed (isConnectedSubtr 3 7 (sphereConnected 9))
      (evaluate ∘∙ (up 7 y , refl)) (fst evaluate ∘ up 7 y , refl) refl
      ∙ sym (LoopTen.lift-along read y)

    control : C.Control 8 (fst sixfold)
    control = C.restrict (fst sixfold) (fst (π'∘∙Hom 16 evaluate))
      (λ x → T.map (λ { (y , p) → ∣ up 7 y , refl ∣₂ , compare y ∙ cong (fst sixfold) p })
        (represent x))
      (C.On.eight e (up 4 (LoopTen.adj read)))

abstract
  control : C.Control 8 (fst sixfold)
  control = T.rec (C.prop 8 (fst sixfold)) On.control stages

  image-bound : ImageBound 8 (fst sixfold)
  image-bound = fst control

  exponent : (x : fst A₃) → pos 8 ℤ[ A₉ ]· fst sixfold x ≡ 1π' 17
  exponent = snd control

  unstable-bound : Bound 32 (fst A₉)
  unstable-bound = FiniteStem.bound image-bound

  stable-bound : Bound 16 (fst A₁₀)
  stable-bound = FiniteStem.halve unstable-bound

  unstable-exponent : (x : fst A₉) → pos 16 ℤ[ A₉ ]· x ≡ 1π' 17
  unstable-exponent = FiniteStem.upstairs exponent

  stable-exponent : (x : fst A₁₀) → pos 16 ℤ[ A₁₀ ]· x ≡ 1π' 18
  stable-exponent = FiniteStem.downstairs unstable-exponent

-- A 2-local EHP condition in degree eleven would suffice. The odd
-- multiple may depend on the class. No odd-primary calculation of
-- π₁₁(S³) is assumed.
module Hopf (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = JamesTest.On h p

  ExactAtThree = (x : fst A₃) → isInKer J.H x → OddKernel.OddLift x

  abstract
    reduce : ExactAtThree → ImageTwo
    reduce exact = J.bound (λ x z → OddKernel.kill x (exponent x) (exact x z))

    complete : ExactAtThree → GroupEquiv Klein A₁₀
    complete exact = StemEightBound.stable (reduce exact)
