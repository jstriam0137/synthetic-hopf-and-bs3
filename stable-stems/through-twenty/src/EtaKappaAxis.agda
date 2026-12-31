{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaKappaAxis where

-- The two successive Sq² rows starting at d₀. Preserve the
-- representative for the first product. The second row removes
-- the possible boundary in degree fifteen at filtration seven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import StableTower
import AdamsDoubleReadout as Read
import StableTimeline
import StableHopfReadings
import FourteenDoubles
import HopfReader
open ST using (∣_∣₂)

module Over (t : T₁₂) (η : S₊∙ 61 →∙ S₊∙ 60) (η′ : S₊∙ 62 →∙ S₊∙ 61)
  (first : HopfReader.At.Detects 60 2 61 η) (second : HopfReader.At.Detects 61 2 62 η′) where
  open StableTimeline.Over t using
    (X₄; module B₄; X₅; o₅; module C₅; X₆; o₆; module B₆; module D₆; h₁)
  module A = StableHopfReadings.Over.FirstEta t η
  module B = StableHopfReadings.Over.SecondEta t η′
  module D = FourteenDoubles.Over t using (a₄)
  module L = C₅.Axis (5 , tt)
  module M = D₆.Single (5 , tt) tt using (onto)

  Product = Σ[ u ∈ (S₊∙ 60 →∙ X₄) ] Σ[ v ∈ (S₊∙ 61 →∙ X₅) ]
    A.A.Reads u D.a₄ × A.B.Reads v ∣ o₅ (5 , tt) ∣₂ × (B₄.S.projection ∘∙ v ≡ u ∘∙ η)

  abstract
    lift-product : A.A.Hit X₄ D.a₄ → T.∥ Product ∥₁
    lift-product = T.rec T.squash₁ (λ { (u , nz) →
      T.map (λ { (v , live , e) → u , v , nz , live , e }) (A.lifts first u nz) })

    hit : A.A.Hit X₄ D.a₄ → B.B.Hit X₆ ∣ o₆ (5 , tt) ∣₂
    hit h = T.rec T.squash₁ (λ { (u , v , nz , live , e) →
      T.map (λ { (w , read , _) → w , read }) (B.lifts second v live) }) (lift-product h)

    mono : A.A.Hit X₄ D.a₄ → isInjective (B₆.proj 60)
    mono h = T.rec (isPropIsInjective (B₆.proj 60))
      (λ { (v , nz) → D₆.injects 60 (M.onto ∣ v ∣₂ nz) }) (hit h)
