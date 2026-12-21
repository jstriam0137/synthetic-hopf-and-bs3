{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalCharts where

-- The two remaining choices lie on S³ and S⁵. In particular neither
-- suspension in the tenth stem needs a choice of a lift of β₁.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; compGroupEquiv)
open import ChosenCharts using (All; K; C; _⊕_)
open import StemSeven.CoprimeSplit using (product)
open import TenthSuspensions using (A)
open import TenthCharts using (five-six)
open import TenthChoices using (Full)
open import BetaDiagonal public using (β₅; β₆; member; suspension; image; nine; three; live; enumerate)
open import NineDetector public using (Choice)
open import ElevenSixths public using (SixthRoot)
import TenthConverses
import NinthCharts
import NinthTorsion
import ElevenRootChart
import ElevenJamesChoice
import ChartExtension

-- A marked, unconditional chart of the subgroup killed by nine.
module Odd = NinthTorsion.Generator β₅ nine three
odd : GroupEquiv (C 9) NinthTorsion.B
odd = Odd.chart

module FromChoice (c : Choice) where
  module Ninth = NinthCharts.Charts c
  module Eleventh = ElevenJamesChoice.With c
  module Tenth where
    open TenthConverses.FromChoice c public
    fifteen-five : GroupEquiv Full (A 5)
    fifteen-five = compGroupEquiv (product idGroupEquiv odd) split-five

    sixteen-six : GroupEquiv Full (A 6)
    sixteen-six = compGroupEquiv fifteen-five five-six

    private
      module G = GroupStr (snd (A 5))
    abstract
      at-one : fst (fst fifteen-five) (((0 , tt) , (0 , tt)) , fone) ≡ β₅
      at-one = cong₂ G._·_ (cong fst (IsGroupHom.pres1 (snd at-two))) Odd.at-one ∙ G.·IdL _

-- Logical implications in both directions. No uniqueness of a choice
-- is asserted, and extracting it can reorder an existing basis.
Data = Choice × SixthRoot

complete : Data → All
complete (c , r) = ChartExtension.extend record
  { fifteen-five = FromChoice.Tenth.fifteen-five c
  ; sixteen-five = ElevenRootChart.From.five r }

recover : All → Data
recover a = NinthCharts.from-three (All.twelve-three a) , ElevenRootChart.from-chart (All.sixteen-five a)

-- Bare charts suffice, and both are retained verbatim.
record Inputs : Type₁ where
  field
    twelve-three : GroupEquiv K (π'Gr 11 (S₊∙ 3))
    sixteen-five : GroupEquiv (K ⊕ C 504) (π'Gr 15 (S₊∙ 5))

restrict : All → Inputs
restrict a = record { twelve-three = All.twelve-three a ; sixteen-five = All.sixteen-five a }

extend : Inputs → All
extend i = record (ChartExtension.extend record
  { fifteen-five = FromChoice.Tenth.fifteen-five (NinthCharts.from-three (Inputs.twelve-three i))
  ; sixteen-five = Inputs.sixteen-five i }) { twelve-three = Inputs.twelve-three i }

section : (i : Inputs) → restrict (extend i) ≡ i
section i = refl
