{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixImage where

-- The full cyclic summand of π₂₂(S⁶) may be taken to die by S⁹.
-- Every element reaching S⁹ from S⁶ thus comes from S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import SixHopfParity using (I₁₁; id₁₁; module L)
open import ChosenCharts using (C; _⊕_)
open import SixteenSixExact using (A₅; A₆; Y; E₅; H; module On)
open import SixteenSixExponent using (Previous; c; exponent)
open import SevenEvenComposite using (E²)
open import SixteenZetaRelation using (E³)
open import ElevenStability using (eleven)
import SixteenSixDouble as D
import SixteenZetaRelation as Z
import ElevenComplete
import CyclicKernelSection
import ExactSectionImage
import SixJames
open IsGroupHom
open S using (∣_∣₂)

E⁴ = compGroupHom E₅ E³
Section : SixJames.James → Type₀
Section h = T.∥ Σ[ s ∈ GroupHom Y A₆ ] ((y : fst Y) → fst (H h) (fst s y) ≡ y)
  × ((y : fst Y) → isInKer E³ (fst s y)) ∥₁

module At (exp : Previous) (h : SixJames.James) (p : SixJames.Agreement h) where
  private
    module With (w : S₊∙ 11 →∙ S₊∙ 6) (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
      module P = D.On.With h p w q
      abstract
        dead : (y : fst Y) → isInKer E³ (fst P.s y)
        dead y = cong (fst E²) (P.killed y) ∙ pres1 (snd E²)

      module Given (e : GroupEquiv (C 504) Y) (x : fst A₆)
        (k : isInKer E³ x) (t : ¬ Period 252 Y (fst (H h) x)) where
        module M = CyclicKernelSection.At (π'-comm 20 {A = S₊∙ 11}) 251 e (H h) E³ P.s P.full dead
        module V = M.With x k t (exponent exp)
        build : Section h
        build = T.∣ V.section , V.lifts , V.dies ∣₁

      abstract
        get : Section h
        get = T.rec2 T.squash₁ (λ e x → Given.build e (fst x) (fst (snd x)) (snd (snd x)))
          (ElevenComplete.Along.cyclic (invGroupEquiv eleven)) (Z.On.exists h p)

  abstract
    section : Section h
    section = T.rec T.squash₁ (λ q → With.get (fst q) (snd q)) (D.On.exists h p)

  module Split (s : GroupHom Y A₆) (r : (y : fst Y) → fst (H h) (fst s y) ≡ y)
    (d : (y : fst Y) → isInKer E³ (fst s y)) =
    ExactSectionImage.At c E₅ (H h) (On.exact h p) (On.annihilate h p) E³ s r d

  abstract
    descend : (x : fst A₆) → isInIm E⁴ (fst E³ x)
    descend x = T.rec T.squash₁ (λ a → Split.descend (fst a) (fst (snd a)) (snd (snd a)) x) section

    chart : isInjective E₅ → T.∥ GroupEquiv (Y ⊕ A₅) A₆ ∥₁
    chart i = T.map (λ a → Split.Mono.chart (fst a) (fst (snd a)) (snd (snd a)) i) section

abstract
  descend : Previous → (x : fst A₆) → isInIm E⁴ (fst E³ x)
  descend exp x = T.rec T.squash₁ (λ a → At.descend exp (fst a) (snd a) x) SixJames.extension

  split : Previous → isInjective E₅ → T.∥ GroupEquiv (Y ⊕ A₅) A₆ ∥₁
  split exp i = T.rec T.squash₁ (λ a → At.chart exp (fst a) (snd a) i) SixJames.extension
