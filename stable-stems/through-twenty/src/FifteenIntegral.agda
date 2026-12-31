{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenIntegral where

-- The complete fifteenth stable stem. The finite chart is a mere
-- existence result. The order-two short axis ηκ is fixed before
-- any chart is chosen, on spheres and on every spectrum section.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (from-base)
open import ChosenCharts using (C; _⊕_)
open import FifteenOdd using (Odd; odd)
import FifteenStructure as Binary

Model = (C 32 ⊕ C 2) ⊕ (C 3 ⊕ C 5)
short : fst Model
short = Binary.short-axis , GroupStr.1g (snd Odd)

module Along {X : Group₀} (e : GroupEquiv Binary.A X) where
  module B = Binary.Along e using (Marked; chart; indivisible; nonzero; order; ηκ-at)
  open B public using (ηκ-at; nonzero; order; indivisible)
  Marked = Σ[ h ∈ GroupEquiv Model X ] fst (fst h) short ≡ ηκ-at

  private
    combine : GroupEquiv Odd Binary.L → B.Marked → Marked
    combine f (g , p) =
      compGroupEquiv (GroupEquivDirProd idGroupEquiv f) g ,
      cong (fst (fst g)) (≡-× refl (IsGroupHom.pres1 (snd f))) ∙ p

  abstract
    marked : T.∥ Marked ∥₁
    marked = T.map2 combine odd B.chart

    chart : T.∥ GroupEquiv Model X ∥₁
    chart = T.map fst marked

module Sphere (k : ℕ) = Along (Stem.stabilize 15 k)
module Section (k : ℕ) = Along (from-base 15 k)

fifteenth-stem : (k : ℕ) → T.∥ GroupEquiv Model (Stem.G 15 k) ∥₁
fifteenth-stem = Sphere.chart
