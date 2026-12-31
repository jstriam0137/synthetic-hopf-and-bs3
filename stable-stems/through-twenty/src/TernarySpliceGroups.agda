{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySpliceGroups where

-- The order-three subgroups used in the splice. Any nonzero
-- point gives a marked chart of the whole subgroup, and on
-- the C₅₀₄ line each such point is itself divisible by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (_·_)
open import ChosenCharts using (C)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import TernarySplice using (L)
import TernaryLine
import StemSeven.ThirdChart as Third
import TernarySpliceKernel as K
import TernarySpliceObstruction as O
import TernaryFourthTest as Fourth

module Span {G : Group₀} (c : Comm G) (n m : ℕ) (size : 3 · m ≡ suc n)
  (e : GroupEquiv (C (suc n)) G) where
  private
    module A = Torsion G c 3 using (scale)
    module R = TernaryLine.At.From G c n m size e using (chart)

  module At (x : fst G) (p : Period 3 G x) (live : ¬ (x ≡ GroupStr.1g (snd G))) where
    private
      chart = Third.On.Inside.chart G x p live A.scale p (Chart.bound 2 _ (R.chart x p live))

    abstract
      generates : (y : fst G) → Period 3 G y → Σ[ k ∈ ℕ ] pos k ℤ[ G ]· x ≡ y
      generates y t = fst (invEq (fst chart) (y , t)) , cong fst (secEq (fst chart) (y , t))

abstract
  seventh : GroupEquiv (C 240) K.D → K.Spans
  seventh e v w p live t = Span.At.generates (π'-comm 19 {A = S₊∙ 14})
    239 80 refl e v p live w t

  eleventh : GroupEquiv (C 504) L → Fourth.Spans
  eleventh e v w (p , live) t = Span.At.generates (π'-comm 25 {A = S₊∙ 16})
    503 168 refl e ∣ v ∣₂ p live ∣ w ∣₂ t

  triple : GroupEquiv (C 504) L → O.Triple
  triple e x t = let y , p = Chart.divide 503 L e 2 168 refl x t in
    T.∣ pos 56 ℤ[ L ]· y , sym (multiply L y 3 56) ∙ p ∣₁
