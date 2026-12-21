{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaBottom where

-- The bottom S⁵ in the five-fold loop of the degree-three fibre.
-- Any defining system for β₁ on S⁵ survives there. We first suspend
-- the putative lift to S¹², where degree three acts by tripling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspendedClasses using (pointed)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class; target-degree)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import HopfLiftDesuspension using (suspend-composite-at)
open import BoundaryTest using (module Fibre; module Adj)
open import CellObstruction using (Null)
open import TenthSuspensions using (A; E₁₁)
open import TripleSphereFibre using (three; Y)
import TripleSphereAction as Triple
import BetaFive
import BetaSeven
import TenthComplete as Ten
import LiteralRise
open ST using (∣_∣₂)

private
  S = S₊∙ 11
  v : S₊∙ 10 →∙ Ω S
  v = Iso.inv (ΩSuspAdjointIso {A = S₊∙ 10}) (idfun∙ S)
  module B = Fibre three v
  module A₄ = Adj {S₊∙ 9} B.test
  module A₃ = Adj {S₊∙ 8} A₄.lower
  module A₂ = Adj {S₊∙ 7} A₃.lower
  module A₁ = Adj {S₊∙ 6} A₂.lower
  module A₀ = Adj {S₊∙ 5} A₁.lower
  module U = LiteralRise.From 14 (S₊∙ 5)
  module M = GroupStr (snd (A 12))
  module P = GroupTheory (A 12)
  module C = Chart 5 (A 12) Ten.chart
  open IsGroupHom

  abstract
    read : (g : S₊∙ 20 →∙ S₊∙ 10) →
      fst (Iso.fun (ΩSuspAdjointIso {A = S₊∙ 20}) (v ∘∙ g)) ≡ suspFun (fst g)
    read g = funExt (λ x → step x ∙ cong (λ z → fst z (suspFun (fst g) x))
      (Iso.sec (ΩSuspAdjointIso {A = S₊∙ 10}) (idfun∙ S)))
      where
      step : (x : S₊ 21) → fst (Iso.fun (ΩSuspAdjointIso {A = S₊∙ 20}) (v ∘∙ g)) x
        ≡ fst (Iso.fun (ΩSuspAdjointIso {A = S₊∙ 10}) v) (suspFun (fst g) x)
      step north = refl
      step south = refl
      step (merid x i) = refl

    action : (f : S₊∙ 21 →∙ S) → fst E₁₁ ∣ three ∘∙ f ∣₂ ≡
      pos 3 ℤ[ A 12 ]· fst E₁₁ ∣ f ∣₂
    action f = cong ∣_∣₂ (suspend-composite-at 10 20 three f)
      ∙ cong (ST.map (_∘∙ suspMap 20 f))
        (cong (fst (suspMapπ'Hom {A = S} 10))
          (Triple.degree 10 ∙ pinchMultiple-class 10 3 (idfun∙ S))
          ∙ suspended-degree-class 10 3)
      ∙ target-degree f 3

    indivisible : (x : fst (A 12)) → ¬ (pos 3 ℤ[ A 12 ]· x ≡ M.inv Ten.β₁)
    indivisible x e = Ten.nonzero (sym (P.invInv Ten.β₁)
      ∙ cong M.inv (sym (M.·IdR _) ∙ cong (M.inv Ten.β₁ M.·_) (sym twice)
        ∙ triple) ∙ P.inv1g)
      where
      twice : pos 2 ℤ[ A 12 ]· M.inv Ten.β₁ ≡ M.1g
      twice = cong (pos 2 ℤ[ A 12 ]·_) (sym e) ∙ sym (multiply (A 12) x 2 3) ∙ C.period x
      triple : pos 3 ℤ[ A 12 ]· M.inv Ten.β₁ ≡ M.1g
      triple = cong (pos 3 ℤ[ A 12 ]·_) (sym BetaSeven.sign)
        ∙ sym (homPresℤ· OddTenth.stable BetaSeven.β₁ (pos 3))
        ∙ cong (fst OddTenth.stable) BetaSeven.three ∙ pres1 (snd OddTenth.stable)
        where import OddTenth

bottom : S₊∙ 5 →∙ Y
bottom = A₀.lower

abstract
  detects : (u : S₊∙ 15 →∙ S₊∙ 5) → BetaFive.Member ∣ u ∣₂ → ¬ Null (fst bottom ∘ fst u)
  detects u m h = T.rec Empty.isProp⊥ (λ { (v′ , p) → indivisible (fst E₁₁ ∣ v′ ∣₂)
    (sym (action v′) ∙ cong (fst E₁₁) (pointed (isConnectedSubtr 3 9 (sphereConnected 11))
      (three ∘∙ v′) (U.literal 6 u) (p ∙ read (U.literal 5 u)) ∙ U.compare 6 u)
      ∙ cong (fst OddTenth.stable) (BetaFive.image ∣ u ∣₂ m) ∙ BetaSeven.sign) })
    (B.At.factor (U.literal 5 u)
      (A₄.raise (fst (U.literal 4 u)) (A₃.raise (fst (U.literal 3 u))
        (A₂.raise (fst (U.literal 2 u)) (A₁.raise (fst (U.literal 1 u)) (A₀.raise (fst u) h))))))
    where import OddTenth
