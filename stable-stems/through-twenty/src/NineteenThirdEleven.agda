{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenThirdEleven where

-- At eleven the first nine Moore pairs are acyclic. The bottom
-- cell of the next pair supplies the full 11-primary group on S³.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)

private module ElevenMooreChart where
  -- Bottom degree and the following degree for the last Moore pair.
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import LoopDetection using (Killed)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StableStems.ClassicalLow using (first)
  import MooreBottomChart

  module C = MooreBottomChart.At 18 9 (20 , refl) (19 , refl) (20 , refl) (19 , refl)
    using (module A; chart; marked; period)
  open C public using (chart; marked; period; module A)
  module B = A.L.First (19 , refl) (19 , refl) using (first)

  abstract
    support : isConnected 5 (typ A.Y)
    support = isConnectedSubtr 5 17 (isConnectedCofib 20 {f = fst A.g}
      (isConnectedFunCancel' (fst A.g) (λ _ → tt) 21
        (isConnected→isConnectedFun 22 (sphereConnected 21))
        (isConnected→isConnectedFun 21 (isConnectedSubtr 21 1 (sphereConnected 21)))))

    next : Killed 2 (π'Gr 21 A.Y)
    next = B.first 10 A.mark (Chart.period 1 _ (first 18))

    high : Killed 22 (π'Gr 21 A.Y)
    high x = multiply (π'Gr 21 A.Y) x 11 2 ∙ cong (pos 11 ℤ[ π'Gr 21 A.Y ]·_) (next x)
      ∙ rUnitℤ· _ (pos 11)

open import Cubical.Foundations.Equiv using (idEquiv)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import PrimeBridge using (Part; module Over)
open import PrimeCofibreTransfer using (Comparison)
open import MooreUnitLayers using (Trivial)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import ElevenIncidence using (Model; stages)
open import ElevenCircleLayer using (G; comm; module At)
open ElevenMooreChart using (module A; support; high; period; chart)
open import PrimeTransfer using (Reduced)

module Primary = Torsion G comm 11
private
  Supported = λ (X : Type₀) → Σ[ q ∈ (X → typ A.Y) ] Comparison 11 q
  Answer = Part 11 G comm (π'Gr 20 A.Y)

  module For (s : Model) where
    open At s using (X; read; module A₁₁; module A₁₀; module B₁₀; module B₁₁)
    V = P.cofib∙ (Model.a₂₁ s)

    abstract
      small : Trivial 11 A₁₀.B
      small = B₁₀.erase 11 (inverse 11 10 10 9 refl) (At.A.At.all s 11
        (inverse 11 2 6 1 refl) (inverse 11 3 4 1 refl) (inverse 11 4 3 1 refl)
        (inverse 11 5 9 4 refl) (inverse 11 6 2 1 refl) (inverse 11 7 8 5 refl)
        (inverse 11 8 7 5 refl) (inverse 11 9 5 4 refl))

      apply : Supported X → T.∥ Answer ∥₁
      apply (q , eq) = Over.result 17 11 {A = A.Y} {X = V} {B = V} support A₁₁.next
        (isConnectedSubtr 3 1 A₁₁.next) q eq (idfun∙ V) isConnectedId
        (λ _ _ _ → snd (idEquiv _)) 2 (inverse 11 2 6 1 refl) high period
        {G = G} comm (read (pt V))

      result : T.∥ Answer ∥₁
      result = T.rec T.squash₁ apply (B₁₁.retain 11 small)

  abstract
    answer : T.∥ Answer ∥₁
    answer = T.rec T.squash₁ For.result stages

abstract
  reduced : Reduced 11 G
  reduced x p = T.rec (Cubical.HITs.SetTruncation.squash₂ _ _) (λ t → fst t x p) answer

  equivalence : T.∥ GroupEquiv (ℤGroup/ 11) Primary.group ∥₁
  equivalence = T.map (λ t → compGroupEquiv chart (snd t)) answer
