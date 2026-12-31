{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyHalfProduct where

-- The class on the left of ⟨κη,η,ν⟩ is the image of the
-- short generator of stem fifteen, specified on S⁴⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import DyadicPowers using (module Op)
open import StableTower
open import StableStems.Range using (module Stem)
open import HopfWitnesses using (η₆₀)
open import KappaTowerFactor using (κ)
open import TwentyConeRepresentative using (S)
open import KappaNuStable using (two)
open import ThreeByThree using (send)
open import StablePrecomposition using (module StableRight)
import FifteenEta
import FourteenBinary
import FourteenMooreAxes
import KappaThirdStage
import KappaEtaObstruction
import EtaSuspensionBridge
import StableTimeline
open ST using (∣_∣₂)
open IsGroupHom

Y = π'Gr 60 S
by-eta = StableRight.precompose 1 57 η₆₀ S
κη : fst Y
κη = fst by-eta κ

abstract
  marked : κη ≡ fst (fst (Stem.stabilize 15 29)) FifteenEta.ηκ
  marked = sym (EtaSuspensionBridge.at-stable FourteenBinary.κ)
    ∙ cong (fst (fst (Stem.stabilize 15 29))) (FifteenEta.on-kappa FourteenBinary.κ FourteenBinary.bracket)

  twice : Op.twice Y κη ≡ Op.1g Y
  twice = sym (pres· (snd by-eta) κ κ) ∙ cong (fst by-eta) (two κ) ∙ pres1 (snd by-eta)

module Over (t : T₁₂) where
  open StableTimeline.Over t using (module B₀; module B₁; module B₂; module B₃; X₄)
  open FourteenMooreAxes.Over t using (module D; module H)
  module K = KappaEtaObstruction.Over t
  p₀ = B₀.S.projection
  p₁ = B₁.S.projection
  p₂ = B₂.S.projection
  p₃ = B₃.S.projection
  down = p₀ ∘∙ (p₁ ∘∙ (p₂ ∘∙ p₃))

  abstract
    fold : {A : Pointed₀} (v : A →∙ X₄) →
      down ∘∙ v ≡ p₀ ∘∙ (p₁ ∘∙ (p₂ ∘∙ (p₃ ∘∙ v)))
    fold v = ∘∙-assoc p₀ (p₁ ∘∙ (p₂ ∘∙ p₃)) v
      ∙ cong (p₀ ∘∙_) (∘∙-assoc p₁ (p₂ ∘∙ p₃) v ∙ cong (p₁ ∘∙_) (∘∙-assoc p₂ p₃ v))

    project : (s : K.A.Product) → ∣ down ∘∙ fst s ∣₂ ≡ κ
    project s = cong ∣_∣₂ (fold (fst s)) ∙ KappaThirdStage.Over.identify t
      (fst H.f₄ ∣ fst s ∣₂) T.∣ fst (B₃.proj 59) ∣ fst s ∣₂ , refl ∣₁
      (λ h → fst (snd (snd s)) (D.invisible ∣ fst s ∣₂ h))

    product : (s : K.A.Product) → ∣ down ∘∙ K.Given.g s ∣₂ ≡ κη
    product s = cong ∣_∣₂ (cong (down ∘∙_) (snd (snd (snd (snd s))))
      ∙ sym (∘∙-assoc down (fst s) η₆₀)) ∙ cong (fst by-eta) (project s)
