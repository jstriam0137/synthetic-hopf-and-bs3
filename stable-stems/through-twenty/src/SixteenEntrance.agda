{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenEntrance where

-- The two axes on S³ survive double suspension. The order-three
-- class dies and the binary comparison on S⁵ requires no choice.

import Cubical.HITs.PropositionalTruncation as T

private module SixteenFifthIntegral where
  -- The James fibre is onto by π₂₁(S⁹) = 0. Its obstruction group is
  -- two-divisible, and its incoming group has exponent six. Therefore
  -- doubles in π₂₁(S⁵) are fourth powers. Finite generation and the
  -- absence of odd torsion force every double to vanish.

  open import ThreeByThree using (send; Period)
  open import StemThree.TwoPrimaryReadout using (multiply)

  private module SixteenFifthBinary where
    -- E² is an isomorphism on the two-torsion subgroups in diagonal
    -- sixteen. The kernel from the fourth sphere consists of the
    -- single involution on the complementary quaternionic axis.

    open import Cubical.Data.Sum.Base as Sum using (_⊎_)
    open import Cubical.Data.Sigma using (_×_)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties

    private module BinaryBoundaryLift where
      -- With an incoming boundary of exponent six and one binary
      -- generator, a nonzero marked involution in the kernel describes
      -- that whole kernel at two. Reduced torsion in the middle group
      -- then descends to the quotient.
      open import Cubical.Foundations.Prelude hiding (lift)
      open import Cubical.Foundations.Equiv using (invEq; secEq)
      open import Cubical.Data.Fin.Base using (Fin; fone)
      open import Cubical.Data.Int.Base using (pos)
      open import Cubical.Relation.Nullary using (¬_)
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
      open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
      open import PrimeTransfer using (Reduced; module Powers)
      open import BinaryTorsionSequence using (Pair; module One; module Odd)
      open IsGroupHom

      module At {B W A : Group₀} (cb : Comm B) (cw : Comm W)
        (d : GroupHom B W) (f : GroupHom W A) (e : GroupEquiv Pair B)
        (exact : (x : fst W) → isInKer f x → isInIm d x)
        (onto : isSurjective f) (small : Reduced 2 W) where
        module X = Torsion W cw 2
        private
          module V = GroupStr (snd W)
          module U = GroupStr (snd A)
          module J = One cb e
          module Correct = Odd.Map 3 (inverse 2 3 1 1 refl) cb J.six cw d
          chart = J.chart
          read : Fin 2 → fst W
          read i = fst d (fst (fst (fst chart) i))
          z = read fone

          abstract
            bound : (w : fst W) → isInKer f w → Period 6 W w
            bound w t = T.rec (V.is-set _ _) (λ { (v , r) → cong (pos 6 ℤ[ W ]·_) (sym r)
              ∙ send {n = 6} d v (J.six v) }) (exact w t)

            points : (w : fst W) → Period 2 W w → isInKer f w → T.∥ (w ≡ V.1g) ⊎ (w ≡ z) ∥₁
            points w p t = T.map (λ { (v , r) → decide (invEq (fst chart) v)
              (cong (fst d) (cong fst (secEq (fst chart) v)) ∙ cong fst r) })
              (Correct.correct (w , p) (exact w t))
              where
              decide : (i : Fin 2) → read i ≡ w → (w ≡ V.1g) ⊎ (w ≡ z)
              decide = ℤ/2-elim {A = λ i → read i ≡ w → (w ≡ V.1g) ⊎ (w ≡ z)}
                (λ q → Sum.inl (sym q ∙ cong (fst d) (cong fst (pres1 (snd chart))) ∙ pres1 (snd d)))
                (λ q → Sum.inr (sym q))

        module Mark (u : fst W) (p : Period 2 W u) (n : ¬ (u ≡ V.1g)) (t : isInKer f u) where
          private
            abstract
              value : u ≡ z
              value = T.rec (V.is-set _ _) (Sum.rec (λ r → Empty.rec (n r)) (λ r → r)) (points u p t)
          abstract
            cases : (w : fst W) → Period 2 W w → isInKer f w → T.∥ (w ≡ V.1g) ⊎ (w ≡ u) ∥₁
            cases w r s = T.map (Sum.map (λ a → a) (_∙ sym value)) (points w r s)

        abstract
          lift : (x : fst A) → Period 4 A x → T.∥ Σ[ v ∈ fst W ] (Period 2 W v) × (fst f v ≡ x) ∥₁
          lift x t = T.map (λ { (v , q) → step v q }) (onto x)
            where
            step : (v : fst W) → fst f v ≡ x → Σ[ u ∈ fst W ] (Period 2 W u) × (fst f u ≡ x)
            step v q = (pos 3 ℤ[ W ]· w) , send {n = 2} (Torsion.scale W cw 3) w
              (Powers.reduce 2 W small 3 w eight) ,
                homPresℤ· f w (pos 3) ∙ cong (pos 3 ℤ[ A ]·_)
                  (homPresℤ· f v (pos 3) ∙ cong (pos 3 ℤ[ A ]·_) q)
                ∙ snd (inverse 4 3 3 2 refl) A x t
              where
              w : fst W
              w = pos 3 ℤ[ W ]· v
              eight : Period 8 W w
              eight = sym (multiply W v 8 3) ∙ multiply W v 6 4
                ∙ bound (pos 4 ℤ[ W ]· v) (homPresℤ· f v (pos 4) ∙ cong (pos 4 ℤ[ A ]·_) q ∙ t)

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import StemSeven.TorsionTransfer using (module Torsion; module At)
    open import FiveFibre using (James; Agreement)
    open import FifteenFifthInclusion using (module L)
    open import FibreCohomology using (down)
    open import ThirteenComplete using (twenty-two-nine)
    open import SixteenMuSigma using (G)
    open import SixteenQuaternionicAxis using (A₄; A₅; E₃; z; period; killed)
    open import SixteenFourthSplitting using (E²; separate; nonzero; mono; factor)
    open import PrimeTransfer using (Reduced)
    open import KleinKernel using (Klein)
    import SixteenFourthSplitting as Split
    import SixteenThirdBinary as Third
    import SixteenJamesKernel as Ker
    import TwelfthIntegral as Twelve
    import MultipleLift
    import PrimeTransfer
    import FifthJamesHalves
    import FiveJames
    import NineJamesDetection as Detection
    import LoopCancellation

    open IsGroupHom

    c = π'-comm 19 {A = S₊∙ 5}
    module Bit = Torsion A₅ c 2
    module Up = At Third.c c E² 2

    module On (h : James) (p : Agreement h) where
      module J = FifthJamesHalves.On h p
      module F = J.F
      module D = J.G
      module U = L.With h J.I₀.j (λ _ → refl) 19
      module V = L.Target 20
      module M = L.Source 19
      W = π'Gr 19 F.fib
      B = π'Gr 21 (S₊∙ 9)
      c₄ = π'-comm 18 {A = S₊∙ 4}
      cw = π'-comm 18 {A = F.fib}
      i = D.A→B 19
      d = compGroupHom V.down (F.B→fib 19)
      project = compGroupHom (F.fib→A 19) M.up
      private
        conn = isConnectedSubtr 4 3 J.I₀.connected
        module N = Detection.For D.fib conn
        module C = LoopCancellation.For D.fib conn 17 (λ u t → down u 20 (J.high u t))
        module Square = MultipleLift.By.Exact 2 (D.fib→A 19) i (D.B→fib 18)
          (D.Ker-A→B⊂Im-fib→A 19) (D.Im-fib→A⊂Ker-A→B 19)
          (D.Ker-B→fib⊂Im-A→B 18) (D.Im-A→B⊂Ker-B→fib 18)
          c₄ (N.halves 17 (λ u t → down u 20 (J.high u t))) C.cancel

      abstract
        onto : isSurjective project
        onto x = T.map (λ { (v , t) → v , cong (fst M.up) t ∙ Iso.sec (fst M.adj) x })
          (F.Ker-A→B⊂Im-fib→A 19 (fst M.down x)
            (isoFunInjective (fst (L.Target.adj 19)) _ _ (isContr→isProp Twelve.nine _ _)))

        exact : (x : fst W) → isInKer project x → isInIm d x
        exact x t = T.map (λ { (v , q) → fst V.up v ,
          cong (fst (F.B→fib 19)) (Iso.ret (fst V.adj) v) ∙ q })
          (F.Ker-fib→A⊂Im-B→fib 19 x (isoFunInjective (fst M.adj) _ _ (t ∙ sym (pres1 (snd M.up)))))

      module With (small : Reduced 2 G) where
        private
          module P = PrimeTransfer.Along 2 c₄ cw i Square.square (Split.reduced small)
          module Q = BinaryBoundaryLift.At (π'-comm 20 {A = S₊∙ 9}) cw d project twenty-two-nine exact onto P.target
          module K = Q.Mark (fst i z) (send {n = 2} i z period)
            (λ t → nonzero (P.reflect z period t)) (sym (U.square z) ∙ killed)

          abstract
            disjoint : (x : fst G) → Period 2 G x → (fst i (fst E₃ x) ≡ fst i z) → Empty.⊥
            disjoint x t r = separate x (cong fst (isInjective→isMono P.hom P.inject
              {fst E₃ x , send {n = 2} E₃ x t} {z , period} (kerGroup≡ P.Y.scale r)))

        abstract
          mono-up : isInjective Up.restriction
          mono-up (x , q) t = kerGroup≡ Third.Bit.scale (T.rec (S.squash₂ _ _) (Sum.rec
            (λ r → mono {x} {1π' 19} (P.reflect _ (send {n = 2} E₃ x q) r ∙ sym (pres1 (snd E₃))))
            (λ r → Empty.rec (disjoint x q r)))
            (K.cases (fst i (fst E₃ x)) (send {n = 2} i _ (send {n = 2} E₃ x q))
              (sym (U.square (fst E₃ x)) ∙ cong fst t)))

          covers : (x : fst A₅) → Period 4 A₅ x →
            T.∥ Σ[ v ∈ fst G ] (Period 2 G v) × (fst E² v ≡ x) ∥₁
          covers x t = T.rec T.squash₁ (λ { (v , q , r) → T.map
            (λ { (w , l) → let b = factor (fst w) (snd w) in
              fst b , fst (snd b) , snd (snd b) ∙ U.square (fst w)
                ∙ cong (fst project) (cong fst l) ∙ r }) (P.onto (v , q)) }) (Q.lift x t)

    module From (bound : Ker.Bound) where
      private
        module A (h : James) (p : Agreement h) = On.With h p (Third.reduced bound)
        abstract
          injective : isInjective Up.restriction
          injective = T.rec (isPropIsInjective Up.restriction) (λ { (h , p) → A.mono-up h p }) FiveJames.extension

          surjective : isSurjective Up.restriction
          surjective (x , q) = T.rec T.squash₁ (λ { (h , p) →
            T.map (λ { (v , r , t) → (v , r) , kerGroup≡ Bit.scale t })
              (A.covers h p x (multiply A₅ x 2 2 ∙ cong (fst Bit.scale) q ∙ pres1 (snd Bit.scale))) }) FiveJames.extension

      comparison : GroupEquiv Third.Bit.group Bit.group
      comparison = BijectionIsoToGroupEquiv (bijIso Up.restriction injective surjective)

      abstract
        reduced : Reduced 2 A₅
        reduced x t = T.rec (S.squash₂ _ _) (λ { (h , p) → T.rec (S.squash₂ _ _)
          (λ { (v , q , r) → cong (fst Bit.scale) (sym r) ∙ send {n = 2} E² v q })
          (A.covers h p x (multiply A₅ x 2 2 ∙ t)) }) FiveJames.extension

        binary : T.∥ GroupEquiv Klein Bit.group ∥₁
        binary = T.map (λ e → compGroupEquiv e comparison) (Third.binary bound)

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import PrimeTransfer using (Reduced; module Powers)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  import StemSeven.CoprimeSplit as CRT
  open import FibreCohomology using (down)
  open import FiveFibre using (James; Agreement)
  open import UnstableClient using (quaternionic)
  open import ThirteenSeven using (A₇; stabilize; two)
  open import ThirteenJames using (Stable)
  open import ThirteenComplete using (module Base)
  open import SixteenMuSigma using (G)
  open import SixteenQuaternionicAxis using (A₄; A₅)
  open SixteenFifthBinary using (c; module On; module From)
  open import SixteenFifthGenerated using (V; generated; Previous)
  open import SixteenJamesKernel using (Bound)
  open import KleinKernel using (Klein)
  import FifteenFifthInclusion as Prior
  import SixteenThirdBinary as Third
  import BinaryTorsionSequence
  import FiveJames
  import EvenResidual
  import NineJamesDetection as Detection
  import DyadicSplitting
  import OddComplement
  open IsGroupHom

  Odd = (r : ℕ) (x : fst A₅) → Period (suc (2 · r)) A₅ x → x ≡ 1π' 21
  Six = (x : fst G) → Period 6 G x

  private
    module X = EvenResidual.At A₅ c
    module U = BinaryTorsionSequence.Odd 15 (inverse 2 15 1 7 refl) (π'-comm 17 {A = S₊∙ 4}) Prior.thirty
    e = quaternionic 18

    abstract
      small : Reduced 8 Prior.A₄
      small x t = multiply Prior.A₄ x 4 2 ∙ cong (pos 4 ℤ[ Prior.A₄ ]·_)
        (Powers.reduce 2 Prior.A₄ U.reduced 6 x (multiply Prior.A₄ x 8 8 ∙ t))
        ∙ rUnitℤ· Prior.A₄ (pos 4)

      six : (x : fst A₇) → Period 6 A₇ x
      six x = multiply A₇ x 2 3 ∙ two _
        (homPresℤ· stabilize x (pos 3) ∙ Chart.period 2 Stable Base.chart _)

      fourth : Six → (x : fst A₄) → Period 30 A₄ x
      fourth exp x = multiply A₄ x 5 6 ∙ cong (pos 5 ℤ[ A₄ ]·_)
        (cong (pos 6 ℤ[ A₄ ]·_) (sym (secEq (fst e) x))
        ∙ send {n = 6} (GroupEquiv→GroupHom e) a (≡-× (six (fst a)) (exp (snd a))))
        ∙ rUnitℤ· A₄ (pos 5)
        where
        a : fst A₇ Cubical.Data.Sigma.× fst G
        a = invEq (fst e) x

    module Read (exp : Six) (h : James) (p : Agreement h) where
      module B = On h p
      module D = B.D
      module W = EvenResidual.At B.W B.cw
      module N = Detection.For D.fib (isConnectedSubtr 4 3 B.J.I₀.connected)
      module R = W.Exact B.i (D.B→fib 18) (D.fib→A 18)
        (D.Ker-B→fib⊂Im-A→B 18) (D.Ker-fib→A⊂Im-B→fib 18) (D.Im-B→fib⊂Ker-fib→A 18)
        (λ a → W.thirty _ (send {n = 30} B.i a (fourth exp a)))
        (N.halves 16 (λ u t → down u 19 (down u 20 (B.J.high u t)))) small

      abstract
        all : (x : fst A₅) → X.Fits x
        all x = T.rec T.squash₁ (λ { (v , t) → subst X.Fits t
          (X.images B.cw B.project v (R.all v)) }) (B.onto x)

  module At (exp : Six) where
    private module O = DyadicSplitting.For V 1
    abstract
      fits : (x : fst A₅) → X.Fits x
      fits x = T.rec T.squash₁ (λ { (h , p) → Read.all exp h p x }) FiveJames.extension

      halves : O.Halves
      halves x = T.map (λ { (v , t) → v ,
        cong₂ X.A._·_ (cong (v X.A.·_) (sym (X.A.·IdR v))) (cong (v X.A.·_) (sym (X.A.·IdR v)))
        ∙ cong (pos 2 ℤ[ A₅ ]· v X.A.·_) (sym (X.A.·IdR _))
        ∙ sym (multiply A₅ v 2 2) ∙ t ∙ cong (x X.A.·_) (X.A.·IdR x) }) (fits x)

    module With (previous : Previous) (odd : Odd) where
      private module M = OddComplement.For.Bound V 1 (generated previous) halves
      abstract
        exponent : (x : fst A₅) → Period 2 A₅ x
        exponent x = cong (x X.A.·_) (X.A.·IdR x)
          ∙ T.rec (S.squash₂ _ _) (λ { (k , p) → odd k _ (p x) }) M.exponent

      module Given (bound : Bound) where
        mark : GroupEquiv Third.Bit.group A₅
        mark = compGroupEquiv (From.comparison bound) (CRT.On.full A₅ c 2 exponent)
        abstract
          twenty-one-five : T.∥ GroupEquiv Klein A₅ ∥₁
          twenty-one-five = T.map (λ e → compGroupEquiv e mark) (Third.binary bound)

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInIm)
open import EighthClassification using (Klein)
open import ThreeByThree using (Period)
open import SixteenJamesKernel using (Bound)
open import SixteenThirdIntegral using (P; Q; module At)
import SixteenThirdBinary as Binary
import FifteenFifthExponent
import FifteenFifthIntegral
import FiveDouble

import SixteenThirdFinite
import SixteenThird
import SixteenOdd
import SixteenOddComplete
import SixteenSixImage as Image
import SixteenSixExponent
open import SixteenZetaRelation using (E³)

bound : Bound
bound = FifteenFifthExponent.At.exponent FiveDouble.division
module Three = At bound SixteenThirdFinite.exponent SixteenOdd.third
module Low = Three.With SixteenThird.chart
module Five = SixteenFifthIntegral.At.With Three.exponent
  (FifteenFifthIntegral.twenty-five FiveDouble.division) SixteenOddComplete.five

A₅ = π'Gr 20 (S₊∙ 5)
A₆ = π'Gr 21 (S₊∙ 6)

comparison : GroupEquiv Binary.Bit.group A₅
comparison = Five.Given.mark bound

abstract
  nineteen-two : T.∥ GroupEquiv P (π'Gr 18 (S₊∙ 2)) ∥₁
  nineteen-two = Low.nineteen-two

  nineteen-three : T.∥ GroupEquiv P (π'Gr 18 (S₊∙ 3)) ∥₁
  nineteen-three = Low.nineteen-three

  twenty-four : T.∥ GroupEquiv Q (π'Gr 19 (S₊∙ 4)) ∥₁
  twenty-four = Low.twenty-four

  twenty-one-five : T.∥ GroupEquiv Klein A₅ ∥₁
  twenty-one-five = Five.Given.twenty-one-five bound

  exponent : (x : fst A₆) → Period 504 A₆ x
  exponent = SixteenSixExponent.exponent Five.exponent

  descend : (x : fst A₆) → isInIm Image.E⁴ (fst E³ x)
  descend = Image.descend Five.exponent
