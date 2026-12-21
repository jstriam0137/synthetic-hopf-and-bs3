{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaFamily where

-- For ⟨f,ν,η,2⟩ in stem 14, the obstruction to compatibility is one
-- canonical class in stem 13. Only the vanishing of the fourth, fifth
-- and twelfth stems is used. Work above the first stable sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import LowProducts using (η)
import EnhancedDegrees
import FourfoldToda
import HigherStems.TodaNullVariation as Variation
import TodaTorsion
open ST using (∣_∣₂)
open IsGroupHom

G = π'Gr 30 (S₊∙ 18)
Period : fst G → Type₀
Period x = pos 2 ℤ[ G ]· x ≡ 1π' 31

module For (twelve : isContr (π' 30 (S₊∙ 18)))
  (f : S₊∙ 26 →∙ S₊∙ 18) (g : S₊∙ 29 →∙ S₊∙ 26)
  (fg : ∣ f ∘∙ g ∣₂ ≡ 1π' 29) where
  module Four = FourfoldToda.Bracket f g (η 26) (degree 29 2)
  module Left = Four.Outer
  module Right = Four.Inner

  private
    module V = Variation.For f g (η 26)
    module X = TodaTorsion.For f g (η 26)
    module Bound = X.Shift (isConnectedSubtr 3 16 (sphereConnected 18)) 2
      (EnhancedDegrees.first 26 ∣ η 26 ∣₂)
    post = π'∘∙Hom 30 f

    abstract
      pre-zero : (u : S₊∙ 30 →∙ S₊∙ 18) →
        ∣ u ∘∙ suspFun∙ (fst (η 26)) ∣₂ ≡ 1π' 31
      pre-zero u = cong (ST.map (_∘∙ suspFun∙ (fst (η 26))))
        (isContr→isProp twelve ∣ u ∣₂ (1π' 30))
        ∙ cong ∣_∣₂ (constantPointed≡ (const∙ _ _ ∘∙ suspFun∙ (fst (η 26))) refl)

      post-zero : (v : π' 31 (S₊∙ 26)) → fst post v ≡ 1π' 31
      post-zero v = cong (fst post) (isContr→isProp (fifth-stem 19) v _)
        ∙ pres1 (snd post)

  abstract
    middle : ∣ g ∘∙ η 26 ∣₂ ≡ 1π' 30
    middle = isContr→isProp (fourth-stem 20) _ _

    last : ∣ η 26 ∘∙ degree 29 2 ∣₂ ≡ 1π' 30
    last = source-degree 29 2 (η 26) ∙ EnhancedDegrees.first 26 ∣ η 26 ∣₂

    right-zero : (c : Right.Choices) → Right.value c ≡ 1π' 31
    right-zero c = isContr→isProp (fifth-stem 19) _ _

    independent : Left.Independent
    independent = V.independent pre-zero (λ v → post-zero ∣ v ∣₂)

    mark : Left.Candidate
    mark = Left.canonical independent (Left.from-null-classes fg middle)

  obstruction : fst G
  obstruction = fst mark

  abstract
    unique : (c : Left.Choices) → Left.value c ≡ obstruction
    unique c = cong fst (Left.candidate-is-prop independent (Left.from-choices c) mark)

    twice : Period obstruction
    twice = T.rec (ST.squash₂ _ _) (λ { (v , e) → sym e ∙ post-zero v })
      (Bound.factor obstruction (snd mark))

    sufficient : obstruction ≡ 1π' 31 → T.∥ Four.System ∥₁
    sufficient z = Four.compatible fg middle last (λ c → unique c ∙ z) right-zero

    necessary : Four.System → obstruction ≡ 1π' 31
    necessary (p , q , r , s , t) = sym (unique (p , q)) ∙ cong ∣_∣₂ s

    criterion : (obstruction ≡ 1π' 31) ≡ T.∥ Four.System ∥₁
    criterion = hPropExt (ST.squash₂ _ _) T.squash₁ sufficient (T.rec (ST.squash₂ _ _) necessary)
