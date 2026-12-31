{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyUpperParity where

-- The two James readings distinguish the extra involutions on
-- S¹⁹ and S²¹. Every stable class already comes from S¹⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableSecond using (second-stem)
open import WhiteheadReadout using (module TwoCases)
open import TwentyRimLift using (g; align)
import TwentyRimLift
import TwentyEtaNotDouble as Eta
import TwentyOneNotDouble as Square
import TwentyNineteenMono
import NineteenNotFourth
import HopfKernel.Brunerie as W
import JamesInvariant
import JamesSuspension
import SquareOrder
import AdjacentHopfParity
import InvolutionKernel
open IsGroupHom
open ST using (∣_∣₂)

module Eighteen = JamesInvariant.James 16 35 (14 , refl) (13 , refl) using (E; H; Y; exact; suspends)
module Nineteen = JamesInvariant.James 17 36 (16 , refl) (15 , refl)
module Twenty = JamesSuspension.Next 18 37 using (module Current; module InRange; module J; E)
module Critical = W.Critical 19
module Low = TwoCases (second-stem 31)
module High = TwoCases (first 34)

A₁₉ = Eighteen.Y
A₂₀ = Nineteen.Y
A₂₁ = Critical.G
E₁₈ = Eighteen.E
E₁₉ = Nineteen.E
E₂₀ = Twenty.E
E₂₁ = Critical.E
H₁₉ = Eighteen.H
H₂₀ = Nineteen.H
w = Critical.square
Stable = Critical.GΣ
module Involution = InvolutionKernel.At A₂₁ w (SquareOrder.OddSquare.On.twice 18 200 refl) using (cases)

private
  module A = TwoCases (first 36) using (cases)
  abstract
    blocked : (x : π' 38 (S₊∙ 18)) → fst E₁₉ (fst E₁₈ x) ≡ g → Empty.⊥
    blocked = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Empty.isProp⊥)) Eta.obstruction

abstract
  onto : isSurjective E₂₀
  onto = Twenty.InRange.onto (19 , refl) (18 , refl)
    (JamesSuspension.Integral.injective 38 Twenty.J.W.w (SquareOrder.EvenSquare.On.infinite 18 tt))

  killed : isInKer E₂₀ g
  killed = Twenty.Current.killed ∣ Eta.G.a ∣₂

  kernel : (x : fst A₂₀) → isInKer E₂₀ x → T.∥ (x ≡ 1π' 40) ⊎ (x ≡ g) ∥₁
  kernel x p = T.map (λ { (v , r) → Sum.map
    (λ q → sym r ∙ cong (fst Twenty.Current.attaching) q ∙ pres1 (snd Twenty.Current.attaching))
    (λ q → sym r ∙ cong (fst Twenty.Current.attaching) (q ∙ first-at-one 36 ∙ cong ∣_∣₂ align))
    (A.cases v) }) (Twenty.Current.preimage (18 , refl) (17 , refl) x p)

  bottom : (x : fst A₁₉) → fst E₁₉ x ≡ g → ¬ isInKer H₁₉ x
  bottom x q p = T.rec Empty.isProp⊥ (λ { (v , t) → blocked v (cong (fst E₁₉) t ∙ q) })
    (Eighteen.exact x p)

  top : (x : fst A₂₀) → fst E₂₀ x ≡ w → ¬ isInKer H₂₀ x
  top x q p = T.rec Empty.isProp⊥ (λ { (v , t) → Square.blocked v (cong (fst E₂₀) t ∙ q) })
    (Nineteen.exact x p)

  lift-eta : isInIm E₁₉ g
  lift-eta = TwentyRimLift.At.lift NineteenNotFourth.nonzero

module Read = AdjacentHopfParity.At E₁₉ E₂₀ E₂₁ H₁₉ H₂₀ Low.one Low.cases High.one High.cases
  TwentyNineteenMono.injective onto Critical.suspension-onto Nineteen.suspends Nineteen.exact
  g w killed Critical.square-suspends-to-zero kernel
  (λ x p → Involution.cases Square.nonzero x (Critical.kernel→multiple x p))
  lift-eta bottom top

open Read public using (module Lower; module Upper; parity) renaming (s to stable)
from-eighteen = compGroupHom E₁₈ stable

abstract
  onward : isSurjective from-eighteen
  onward z = let x , p , q = Lower.lift z in T.map
    (λ { (v , r) → v , cong (fst stable) r ∙ q }) (Eighteen.exact x p)

  before : (x : π' 38 (S₊∙ 18)) → isInKer from-eighteen x → isInKer E₁₈ x
  before x p = Read.low (fst E₁₈ x) p (Eighteen.suspends x)
