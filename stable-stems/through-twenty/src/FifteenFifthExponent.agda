{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifthExponent where

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module FifteenFifthDivision where
  -- For the odd complement it remains to show that 2G = 4G. The Hopf
  -- image of 63x has period eight. Subtract the marked involution if
  -- necessary, then divide in the kernel through the James fibre.
  import Cubical.Data.Sum.Base as Sum
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import ThreeByThree using (send; Period)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import FibreCohomology using (down)
  open import FiveFibre using (James; Agreement)
  open import FifteenFifthInclusion using (A₅; A₉; H; thirty; module On)
  open import FifteenFourthKernel using (reduced)
  open import FifteenFifthBinary using (c; module At)
  open import FifteenFifthBracket using (Witness; exists)
  import FifteenFifthHopf as Hopf
  import FiveJames
  import EvenResidual
  import NineJamesDetection as Detection
  import DyadicSplitting
  open import FiniteUnstableGeneration using (module Sphere)
  open IsGroupHom

  module X = EvenResidual.At A₅ c using (module A; Fits; images; involution; odd; undo)
  private module Y = GroupStr (snd A₉)

  module Read (h : James) (p : Agreement h) where
    module B = On h p

    module I = Hopf.On h p using (image)
    private
      cw = π'-comm 17 {A = B.F.fib}
      module W = EvenResidual.At B.W cw using (module Exact; thirty)
      module N = Detection.For B.D.fib (isConnectedSubtr 4 3 B.J.I₀.connected) using (halves)
      module V = W.Exact B.i (B.D.B→fib 17) (B.D.fib→A 17)
        (B.D.Ker-B→fib⊂Im-A→B 17) (B.D.Ker-fib→A⊂Im-B→fib 17) (B.D.Im-B→fib⊂Ker-fib→A 17)
        (λ a → W.thirty _ (send {n = 30} B.i a (thirty a)))
        (N.halves 15 (λ u t → down u 18 (down u 19 (down u 20 (B.J.high u t)))))
        reduced using (all)

      abstract
        kernel : (x : fst A₅) → isInKer (H h) x → X.Fits x
        kernel x t = T.rec T.squash₁ (λ { (v , e) →
          subst X.Fits e (X.images cw B.project v (V.all v)) }) (B.liftable x t)

        eight : (x : fst A₅) → Period 8 A₉ (fst (H h) (pos 63 ℤ[ A₅ ]· x))
        eight x = cong (pos 8 ℤ[ A₉ ]·_) (homPresℤ· (H h) x (pos 63))
          ∙ sym (multiply A₉ (fst (H h) x) 8 63) ∙ Hopf.Nine.exponent _

    module Mark (w : Witness) where
      module L = At w using (module Read; py; y)
      module R = L.Read h p using (hopf)
      private
        abstract
          second : (x : fst A₅) → fst (H h) x ≡ Hopf.q → X.Fits x
          second x t = X.undo x L.y (X.involution L.y L.py)
            (kernel _ (pres· (snd (H h)) x (X.A.inv L.y)
              ∙ cong₂ Y._·_ (t ∙ sym R.hopf) (presinv (snd (H h)) L.y) ∙ Y.·InvR _))

      abstract
        all : (x : fst A₅) → X.Fits x
        all x = X.odd 31 x (T.rec T.squash₁ (Sum.rec (kernel _) (second _))
          (I.image 3 _ (eight x)))

  private
    module O = DyadicSplitting.For (Sphere.G 3 15) 1 using (Halves)

  abstract
    fits : (x : fst A₅) → X.Fits x
    fits x = T.rec2 T.squash₁ (λ { w (h , p) → Read.Mark.all h p w x }) exists FiveJames.extension

    halves : O.Halves
    halves x = T.map (λ { (v , t) → v ,
      cong₂ X.A._·_ (cong (v X.A.·_) (sym (X.A.·IdR v))) (cong (v X.A.·_) (sym (X.A.·IdR v)))
      ∙ cong (pos 2 ℤ[ A₅ ]· v X.A.·_) (sym (X.A.·IdR _))
      ∙ sym (multiply A₅ v 2 2) ∙ t ∙ cong (x X.A.·_) (X.A.·IdR x) }) (fits x)

private module FifteenFifthGenerated where
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Nat.Order using (≤-+-transʳ; <-irrefl)
  import Cubical.Data.Empty as ⊥
  open import StableStems.ClassicalLow using (first)
  open import SecondStem using (second-stem)
  open import StableStems.Third using (third-stem)
  open import UnstableClient using (nine-five; ten-five; eleven-five; twelve-five)
  open import LowClassification using (thirteen-five)
  open import ChosenCharts using (module All)
  open import RimProjection using (complete)
  open import TwelfthSummary using (module Coordinates)
  open import StemComplete using (coordinates)
  open import ThirteenBottomComplete using (eighteen-five)
  open import FourteenFifthComplete using (nineteen-five)
  open import FiniteStableGroups using (along; finite)
  open import FiniteUnstableGeneration using (module Sphere; mere; _⊗_)
  open import GeneratedFrames using (Generated)

  module F = Sphere 3
  V = F.G 15
  private
    module A = All complete
    two = finite 2
    K = two ⊗ two
    P = two ⊗ K

    charts : F.Inputs 15
    charts 0 _ = along (fst (first 2)) two
    charts 1 _ = along (fst (second-stem 1)) two
    charts 2 _ = along (fst (third-stem 0)) (finite 24)
    charts 3 _ = along (fst nine-five) two
    charts 4 _ = along (fst ten-five) two
    charts 5 _ = along (fst eleven-five) two
    charts 6 _ = along (fst twelve-five) (finite 30)
    charts 7 _ = along (fst thirteen-five) two
    charts 8 _ = along (fst A.fourteen-five) P
    charts 9 _ = along (fst A.fifteen-five) ((finite 8 ⊗ two) ⊗ finite 9)
    charts 10 _ = along (fst A.sixteen-five) (K ⊗ finite 504)
    charts 11 _ = along (fst (Coordinates.seventeen-five (coordinates complete))) P
    charts 12 _ = along (fst eighteen-five) ((finite 3 ⊗ two) ⊗ two)
    charts 13 _ = mere (T.map fst nineteen-five) (K ⊗ finite 3)
    charts (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc j)))))))))))))) p =
      ⊥.rec (<-irrefl (≤-+-transʳ {m = 16} {k = j} p))

  abstract
    generated : Generated V
    generated = F.generated 15 charts

open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; compose; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import MultipleLift using (Divides)
open import PrimeTransfer using (module Along)
open import OddGraph15 using (E²)
open import ChosenCharts using (C)
open import FifteenFifthInclusion using (A₅)
open FifteenFifthGenerated using (V; generated)
open FifteenFifthDivision using (halves)
open import FifteenCirclePrimes using (G)
import FifteenThirdExponent as Third
import FifteenCircleFive as Five
import FifteenFifth as Three
import OddLower15
import OddComplement
import SmallPrimeTest
open IsGroupHom

c = π'-comm 18 {A = S₊∙ 5}
module Primary = Torsion A₅ c 5
module Test = SmallPrimeTest.Test A₅ using (Away)
private
  module A = GroupStr (snd A₅)
  module B = GroupStr (snd G)
  e = E² 0
  b = π'-comm 16 {A = S₊∙ 3}

abstract
  away : Test.Away
  away m h t q x r = T.rec (A.is-set _ _) (λ { (v , p , u) → sym u ∙ cong (fst e)
      (sym (snd i G v p) ∙ cong (pos (fst i) ℤ[ G ]·_) (Third.exponent v)
        ∙ rUnitℤ· G (pos (fst i))) ∙ pres1 (snd e) })
    (OddLower15.From3.lift m h t (compose h h) q (1π' 18) x (r ∙ sym (pres1 (snd e))))
    where
    i : Inverse m 30
    i = compose h (compose t q)

module At (d : Divides 5 (E² 0)) where
  module P = Along 5 b c e d Five.reduced
  module I = OddComplement.For.AtPrimes V 1 generated halves away Three.reduced P.target using (kill)
  chart : T.∥ GroupEquiv (C 5) Primary.group ∥₁
  chart = T.map (λ u → compGroupEquiv u P.equivalence) Five.chart

  abstract
    exponent : (x : fst A₅) → Period 30 A₅ x
    exponent x = multiply A₅ x 15 2
      ∙ cong (pos 15 ℤ[ A₅ ]·_) (cong (x A.·_) (A.·IdR x)) ∙ I.kill x
