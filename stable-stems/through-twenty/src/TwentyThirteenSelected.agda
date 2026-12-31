{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TwentyThirteenSelected where

-- E₁₂ is onto since W₁₂ is monic on the eighth stem. The two
-- intrinsic axes from S¹¹ die on S¹³ and the stable coordinate
-- dies for every lift of W₁₄·120σ. Thus the eight candidate
-- lifts from the H₁₂ section suffice, even without a stable chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; invEquiv; idEquiv)
open import Cubical.Data.Fin using (Fin; factorEquiv; discreteFin)
open import Cubical.Data.Sigma using (discreteΣ; ≃-×)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import SelectedFinite
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import ChosenCharts using (K; P)
open import KappaNuSquare using (X)
open import TwentyRimTransfer using (A; E₁₃; E₁₄; P₁₄; module Y)
open import TwentyTwelveColumn using (E₁₂; module J)
open import TwentyThirteenInput using (axis)
open import TwentyStableReturn using (st₁₂)
open import TwentyTwelveLift using (section; square)
open import ThreeByThree using (send; Period)
import TwentyElevenTransfer
import TwentyElevenAxes
import ChosenNinthCube as N
import TwentyChosenEleven as Low
import TwentyChosenTwelve as U
import TwentyFourteenIntegral
import TwentyThirteenLift
import NineteenUpperAscent
import NineteenTenAscent
import IndexedSuspensions as I
open IsGroupHom

private
  module Upper = NineteenUpperAscent.From NineteenTenAscent.eleven
  module D = GroupStr (snd (A 13))
  module V = GroupStr (snd X)
  module C = U.Intrinsic
  module B = Low.Intrinsic
  z = fst P₁₄ axis
  row : fst P → fst (A 12)
  row u = fst section (fst (fst (N.at 12)) u)
  test : fst P → fst (A 14)
  test u = fst E₁₃ (fst E₁₂ (row u))

  abstract
    onto : isSurjective E₁₂
    onto = J.InRange.onto (3 , refl) (2 , refl) Upper.twelve-mono

    zero : (y : fst (A 12)) → fst E₁₃ (fst E₁₂ y) ≡ z → isInKer st₁₂ y
    zero y q = I.Classes.unpack 65 45 _ _ (split 31 11 3 31 y)
      ∙ cong (fst (iterate 34 14 31)) (cong (fst E₁₄) q ∙ Y.Current.killed axis)
      ∙ pres1 (snd (iterate 34 14 31))

    reduce : (k : fst K) (u : fst P) →
      fst E₁₂ (fst (fst C.chart) ((k , V.1g) , u)) ≡ fst E₁₂ (row u)
    reduce k u =
      let a = fst (fst B.chart) (k , V.1g)
      in pres· (snd E₁₂) (fst TwentyElevenTransfer.E₁₁ a) (row u)
         ∙ cong (D._· fst E₁₂ (row u))
            (cong (fst TwentyElevenAxes.up) (B.first k) ∙ Low.Over.killed k)
         ∙ D.·IdL _

    read : (k : fst K) (x : fst X) (u : fst P) →
      fst E₁₃ (fst E₁₂ (fst (fst C.chart) ((k , x) , u))) ≡ z → test u ≡ z
    read k x u p = cong (fst E₁₃)
      (sym (reduce k u) ∙ cong (λ v → fst E₁₂ (fst (fst C.chart) ((k , v) , u)))
        (sym (zero (fst (fst C.chart) ((k , x) , u)) p) ∙ C.stable k x u)) ∙ p

    hits : (y : fst (A 12)) → fst E₁₃ (fst E₁₂ y) ≡ z → Σ[ u ∈ fst P ] test u ≡ z
    hits y p =
      let (k , x) , u = invEq (fst C.chart) y
      in u , read k x u (cong (fst E₁₃) (cong (fst E₁₂) (secEq (fst C.chart) y)) ∙ p)

    possible : T.∥ Σ[ u ∈ fst P ] test u ≡ z ∥₁
    possible = T.rec T.squash₁ (λ { (v , t , r) → T.map
      (λ { (y , p) → hits y (cong (fst E₁₃) p ∙ r) }) (onto v) })
      TwentyThirteenLift.exists

    dec : Discrete (fst (A 14))
    dec = T.rec isPropDiscrete (λ e → EquivPresDiscrete (fst e)
      (discreteΣ (discreteΣ discreteFin (λ _ → discreteFin))
        (λ _ → discreteΣ discreteFin (λ _ → discreteΣ discreteFin (λ _ → discreteFin)))))
      TwentyFourteenIntegral.thirty-four-fourteen

  index : fst P ≃ Fin 8
  index = compEquiv (≃-× (idEquiv (Fin 2)) (factorEquiv {2} {2}))
    (factorEquiv {2} {4})

  abstract
    chosen : Σ[ u ∈ fst P ] test u ≡ z
    chosen = SelectedFinite.At.choose (λ u → test u ≡ z) (λ u → dec (test u) z)
      (invEquiv index) possible

generator : fst (A 13)
generator = fst E₁₂ (row (fst chosen))

suspends : fst E₁₃ generator ≡ fst P₁₄ axis
suspends = snd chosen

abstract
  twice : Period 2 (A 13) generator
  twice = send {n = 2} E₁₂ (row (fst chosen)) (send {n = 2} section _ (square _))
