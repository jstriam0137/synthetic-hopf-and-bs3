{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthRightKernel where

-- The unstable part of the ambiguity on the right is killed by ν₆.
-- In W₉ = σ₉η₁₆ − η₉σ₁₀ the second summand dies at once. The first
-- factors through W₆ν₁₁² and the vanishing group π₂₆(S¹⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Data.Sum as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import StableStems.SixthProducts using (marked-product)
open import HigherStems.HopfPrimary using (σ)
open import SuspensionComposition using (iterate; raise; module Post)
open import LowProducts using (η; ν; ν²)
open import SixthImage using (module W)
open import SixthNuSigmaEta using (wν²; products)
open import MuClassification using (exists)
open import SeventeenNineLine using (cases; marked; z)
open import SeventeenNineKernel using (X; Y; P; E₉)
open import TwentySixthExact using (A₆)
open import SeventeenNineSigma using (up)
open import NineClassification using (μ)
import NineWhitehead as Whitehead
import TwelfthStable
open ST using (∣_∣₂)
open IsGroupHom

post = π'∘∙Hom 25 (ν 1)
private
  module A = GroupStr (snd A₆)
  module B = GroupStr (snd X)
  v = (ν 1 ∘∙ σ 0) ∘∙ η 13

  abstract
    square : ∣ Stem.suspend 6 ν² 3 ∣₂ ≡ ∣ raise 10 7 3 (ν 3) ∘∙ raise 13 10 3 (ν 6) ∣₂
    square = cong (fst (iterate 13 7 3)) (sym marked-product)
      ∙ Post.natural 13 10 7 (ν 3) 3 ∣ ν 6 ∣₂

    tail : (g : S₊∙ 26 →∙ S₊∙ 17) → ST.map (_∘∙ g) wν² ≡ A.1g
    tail g = cong ∣_∣₂ (∘∙-assoc W.w (Stem.suspend 6 ν² 3) g)
      ∙ cong (fst (π'∘∙Hom 25 W.w))
        (cong (ST.map (_∘∙ g)) square
          ∙ cong ∣_∣₂ (∘∙-assoc (ν 6) (ν 9) g)
          ∙ cong (fst (π'∘∙Hom 25 (ν 6))) (isContr→isProp (TwelfthStable.stable 0) ∣ ν 9 ∘∙ g ∣₂ (1π' 26))
          ∙ pres1 (snd (π'∘∙Hom 25 (ν 6))))
      ∙ pres1 (snd (π'∘∙Hom 25 W.w))

    left : (g : S₊∙ 26 →∙ S₊∙ 17) → ∣ v ∘∙ g ∣₂ ≡ A.1g
    left g = Sum.rec (λ p → cong (ST.map (_∘∙ g)) p ∙ cong ∣_∣₂ (constantPointed≡ _ refl))
      (λ p → cong (ST.map (_∘∙ g)) p ∙ tail g)
      (products (ν 1) (σ 0) ∣ η 13 ∣₂)

    right : (g : S₊∙ 26 →∙ S₊∙ 17) → ∣ ν 1 ∘∙ ((η 6 ∘∙ σ 1) ∘∙ g) ∣₂ ≡ A.1g
    right g = cong ∣_∣₂ (cong (ν 1 ∘∙_) (∘∙-assoc (η 6) (σ 1) g)
      ∙ sym (∘∙-assoc (ν 1) (η 6) (σ 1 ∘∙ g)))
      ∙ cong (ST.map (_∘∙ (σ 1 ∘∙ g))) (isContr→isProp (fourth-stem 0) ∣ ν 1 ∘∙ η 6 ∣₂ (1π' 10))
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    killed : (x : fst Y) → isInKer post (fst P x)
    killed = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let f = LowProducts.StableRight.precompose 9 6 g (S₊∙ 9)
          u = Whitehead.L.ση
          w = Whitehead.ησ
      in cong (fst post) (cong (fst f) (sym Whitehead.square)
          ∙ pres· (snd f) u (GroupStr.inv (snd Whitehead.W.G) w)
          ∙ cong (fst f u B.·_) (presinv (snd f) w))
        ∙ pres· (snd post) (fst f u) (B.inv (fst f w))
        ∙ cong₂ A._·_ (cong ∣_∣₂ (sym (∘∙-assoc (ν 1) (σ 0 ∘∙ η 13) g)
            ∙ cong (_∘∙ g) (sym (∘∙-assoc (ν 1) (σ 0) (η 13)))) ∙ left g)
          (presinv (snd post) (fst f w) ∙ cong A.inv (right g) ∙ GroupTheory.inv1g A₆)
        ∙ A.·IdR _

    zero : isInKer post z
    zero = T.rec (A.is-set _ _) (λ c → cong (fst post) (marked c) ∙ killed (fst up (μ c))) exists

abstract
  kernel : (x : fst X) → isInKer E₉ x → isInKer post x
  kernel x t = T.rec (A.is-set _ _) (Sum.rec (λ p → cong (fst post) p ∙ pres1 (snd post))
    (λ p → cong (fst post) p ∙ zero)) (cases x t)
