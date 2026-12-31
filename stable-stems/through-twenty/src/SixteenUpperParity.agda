{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenUpperParity where

-- The two non-stable involutions are detected by independent parities.
-- On S¹⁷ the parity is H₁₆ descended across E₁₆. On S¹⁵ the parity is
-- simply H₁₅. In both dimensions the other coordinate is stabilization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import WhiteheadReadout using (module TwoCases)
open import SeventeenSection
open import SixteenUpperKernels using (fifteen; killed; sixteen; seventeen)
open import SixteenRimLift using (g; Live)
import SixteenRimLift as Rim
import SixteenEtaNotDouble as Test
import JamesInvariant
import AdjacentHopfParity
open IsGroupHom

module Fourteen = JamesInvariant.James 12 27 (10 , refl) (9 , refl) using (E; H; Y; exact; suspends)
E₁₄ = Fourteen.E
H₁₅ = Fourteen.H
A₁₅ = Fourteen.Y
A₁₇ = Seventeen.G
Stable = Seventeen.GΣ
from-fourteen = compGroupHom E₁₄ from-fifteen

private
  module A = TwoCases (second-stem 23) using (cases; one)
  module B = TwoCases (first 26) using (cases; one)
  abstract
    blocked-eta : (x : π' 30 (S₊∙ 14)) → fst E₁₅ (fst E₁₄ x) ≡ g → Empty.⊥
    blocked-eta = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Empty.isProp⊥)) Test.obstruction

    detects-eta : (x : fst A₁₅) → fst E₁₅ x ≡ g → ¬ isInKer H₁₅ x
    detects-eta x q k = T.rec Empty.isProp⊥ (λ { (v , t) → blocked-eta v (cong (fst E₁₅) t ∙ q) })
      (Fourteen.exact x k)

module At (live₁₅ : Live) where
  module Read = AdjacentHopfParity.At E₁₅ E₁₆ E₁₇ H₁₅ H₁₆ A.one A.cases B.one B.cases
    fifteen onto Seventeen.suspension-onto Fifteen.suspends Fifteen.exact
    g w killed Seventeen.square-suspends-to-zero sixteen seventeen
    (Rim.At.lift live₁₅) detects-eta hopf
    using (module Descend; module Lower; module Upper; low; parity)
  open Read public using (module Lower; module Upper; parity)
  module D = Read.Descend

  abstract
    onward : isSurjective from-fourteen
    onward z = let x , p , q = Lower.lift z in T.map
      (λ { (v , r) → v , cong (fst from-fifteen) r ∙ q }) (Fourteen.exact x p)

    kernel : (x : π' 30 (S₊∙ 14)) → isInKer from-fourteen x → isInKer E₁₄ x
    kernel x p = Read.low (fst E₁₄ x) p (Fourteen.suspends x)
