{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NullCharts where

-- It is enough to choose components of three spaces of fillings.
-- Only the first has been identified with the precise chart ambiguity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsGroupHom)
open import ChosenCharts using (All; K; C; _⊕_)
import MooreChoice as M
import ElevenQuadratic as Q
import ElevenAttaching as R
import ElevenBinaryLift as L
import DiagonalCharts as D
import ChartExtension

private
  charts : (G H : Group₀) → isSet (GroupEquiv G H)
  charts G H = isSetΣ (isOfHLevel≃ 2 (GroupStr.is-set (snd G)) (GroupStr.is-set (snd H)))
    (λ _ → isProp→isSet (isPropIsGroupHom G H))

Quadratic = ST.∥ Q.Null ∥₂
Cubic = ST.∥ R.Null ∥₂
Fillings = M.Classes × Quadratic × Cubic

fifteen : M.Classes → GroupEquiv ((C 8 ⊕ C 2) ⊕ C 9) (π'Gr 14 (S₊∙ 5))
fifteen c = D.FromChoice.Tenth.fifteen-five (M.choose c)

sixteen : Quadratic → Cubic → GroupEquiv (K ⊕ C 504) (π'Gr 15 (S₊∙ 5))
sixteen = ST.rec2 (charts _ _) L.With.Together.five-chart

complete : Fillings → All
complete (c , p , q) = ChartExtension.extend record
  { fifteen-five = fifteen c
  ; sixteen-five = sixteen p q }

recover-first : All → M.Classes
recover-first a = M.recover (fst (D.recover a))

abstract
  inhabited : T.∥ Fillings ∥₁
  inhabited = T.map2 _,_ (T.map (λ e → fst e (0 , tt)) M.classification)
    (T.map2 (λ p q → ST.∣ p ∣₂ , ST.∣ q ∣₂) Q.inhabited R.inhabited)
