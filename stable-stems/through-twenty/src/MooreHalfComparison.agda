{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreHalfComparison where

-- The two axes on S³ in the sixteenth diagonal already factor.
-- Choose a half of η₃ on S⁶ and one of μ₃ on S¹⁴. Composing with
-- the double suspensions gives the required halves on S²¹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspendedEtaChain using (η₃)
open import ChosenCharts using (All; module All)
open import OddSphereFiniteness using (module Odd)
open import ReflectingJamesReadout using (james)
open import MooreHalfComposition using (module At; module Along)
open ST using (∣_∣₂)

module Target = At james 18
module A = At james 3
module B = At james 11
private
  module First = Along james 3 18
  module Second = Along james 11 18
  E₂ = suspMapπ'Hom {A = S₊∙ 2} 17
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 17

  abstract
    table : All → Fin 336 ≃ fst B.Y
    table t = compEquiv (invEquiv (factorEquiv {16} {21}))
      (compEquiv (≃-× (compEquiv (invEquiv (factorEquiv {4} {4}))
        (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))) (invEquiv (factorEquiv {3} {7})))
        (fst (All.fourteen-three t)))

    first : (w : fst (π'Gr 17 (S₊∙ 3))) →
      fst E₂ (ST.map (HopfMap ∘∙_) w) ≡ First.product ∣ η₃ ∣₂ (fst E₃ w)
    first = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
      (suspend-composite-at 2 17 HopfMap g)

    second : (v : S₊∙ 19 →∙ S₊∙ 12) (w : fst B.G) →
      Second.product w ∣ v ∣₂ ≡ ST.map (_∘∙ v) w
    second v = ST.elim (λ _ → ST.isSetPathImplicit) λ g → refl

abstract
  short : Fin 12 ≃ fst A.Y → T.∥ A.Half ∣ η₃ ∣₂ ∥₁ →
    (x : fst (π'Gr 17 (S₊∙ 3))) → Target.Half (fst E₂ (ST.map (HopfMap ∘∙_) x))
  short e h x = subst Target.Half (sym (first x))
    (First.extend ∣ η₃ ∣₂ (A.Select.choose e (isFinSet→Discrete (Odd.finite 1 0)) ∣ η₃ ∣₂ h)
      (fst E₃ x))

  long : All → (m : fst B.G) → T.∥ B.Half m ∥₁ →
    (v : S₊∙ 19 →∙ S₊∙ 12) → Target.Half (ST.map (_∘∙ v) m)
  long t m h v = subst Target.Half (second v m)
    (Second.extend m (B.Select.choose (table t) (isFinSet→Discrete (Odd.finite 1 8)) m h) ∣ v ∣₂)
