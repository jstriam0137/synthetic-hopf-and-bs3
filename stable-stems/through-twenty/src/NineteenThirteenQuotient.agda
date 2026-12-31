{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenThirteenQuotient where

-- The two surviving stable axes come from S¹¹. The new coordinates
-- on S¹³ are exactly H₁₂, taken on any desuspension. Its kernel
-- over stabilization has at most four elements by the two intervening
-- Whitehead columns. Hence the four Hopf values distinguish all lifts.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import DetectedQuotient

private module GeneratedZeroLifts where
  -- For a quotient with two cyclic axes and a 2-divisible summand,
  -- only the two axes have to be lifted with zero reading.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  import CyclicAxes
  open IsGroupHom

  module At (m n : ℕ) {A B C L : Group₀}
    (p : GroupHom A B) (h : GroupHom A C)
    (onto : isSurjective p)
    (e : GroupEquiv (DirProd (DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))) L) B)
    (double : GroupEquiv L L)
    (twice : (x : fst L) → fst (fst double) x ≡ GroupStr._·_ (snd L) x x)
    (period : (v : fst C) → GroupStr._·_ (snd C) v v ≡ GroupStr.1g (snd C)) where
    open DetectedQuotient.At p h using (ZeroLift)
    D = DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))
    module Axis = CyclicAxes.With m n {D} idGroupEquiv using (module Map; i; j; left; right)
    private
      module G = GroupStr (snd D)
      module V = GroupStr (snd L)
      module W = GroupStr (snd C)
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
      include : GroupHom D (DirProd D L)
      include = (λ x → x , V.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (V.·IdR _)))
      f = compGroupHom include (GroupEquiv→GroupHom e)
      module Tst = Axis.Map f using (evaluate)

      abstract
        add : (x y : fst B) → ZeroLift x → ZeroLift y → ZeroLift (x Y.· y)
        add x y = T.map2 λ { (u , q , a) (v , r , b) → u X.· v ,
          (pres· (snd h) u v ∙ cong₂ W._·_ q r ∙ W.·IdR _) , pres· (snd p) u v ∙ cong₂ Y._·_ a b }

        multiples : (k : ℕ) (x : fst B) → ZeroLift x → ZeroLift (pos k ℤ[ B ]· x)
        multiples k x = T.map λ { (u , q , a) → pos k ℤ[ A ]· u ,
          (homPresℤ· h u (pos k) ∙ cong (pos k ℤ[ C ]·_) q ∙ rUnitℤ· C _) ,
          homPresℤ· p u (pos k) ∙ cong (pos k ℤ[ B ]·_) a }

        odd : (x : fst L) → ZeroLift (fst (fst e) (G.1g , x))
        odd x = let y = invEq (fst double) x
          in T.map (λ { (v , t) → v X.· v ,
            (pres· (snd h) v v ∙ period _) ,
            pres· (snd p) v v ∙ cong₂ Y._·_ t t ∙ sym (pres· (snd e) (G.1g , y) (G.1g , y))
            ∙ cong (fst (fst e)) (≡-× (G.·IdR _) (sym (twice y) ∙ secEq (fst double) x)) })
            (onto (fst (fst e) (G.1g , y)))

    abstract
      all : ZeroLift (fst f Axis.left) → ZeroLift (fst f Axis.right) → (x : fst B) → ZeroLift x
      all a b x = let u , v = invEq (fst e) x
        in subst ZeroLift (sym (pres· (snd e) (u , V.1g) (G.1g , v))
            ∙ cong (fst (fst e)) (≡-× (G.·IdR _) (V.·IdL _)) ∙ secEq (fst e) x)
          (add (fst f u) (fst (fst e) (G.1g , v))
            (subst ZeroLift (sym (Tst.evaluate u))
              (add _ _ (multiples (Axis.i u) (fst f Axis.left) a)
                (multiples (Axis.j u) (fst f Axis.right) b))) (odd v))

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StableStems.Range using (module Stem)
open import MarkedSixth using (sixth-stem)
open import EighthClassification using (eighth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; image-via; source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import SuspensionComposition using (iterate)
open import FiniteKernelLift using (chart)
open import HigherBinary using (module Stem19)
open import NineteenMiddleColumns
open import NineteenUpperSizes using (line; axis; P₁₄; S)
open import NineteenRimParity using (stable; module Split)
open import NineteenRimHopf using (parity; triangle; earlier; from-thirteen)
open import NineteenSection using (Model; sphere; a; b; first; second)
import NineteenElevenLifts as Lift
import NineteenTwelveHopf as Low
import NineteenUpperAscent as Size
import IndexedSuspensions as I

import CompositeKernel
open IsGroupHom

project = compGroupHom from-thirteen stable
D = Stem.G 8 11
module K = CompositeKernel.Along E₁₃ E₁₄
module Read = DetectedQuotient.At project Low.hopf

private
  module L = GroupStr (snd Stem19.L)
  module H = GroupStr (snd D)
  abstract
    halves : (x : fst Stem19.L) → fst (fst Stem19.twice) x ≡ x L.· x
    halves x = Σ≡Prop (λ _ → T.squash₁) refl

    two : (x : fst D) → x H.· x ≡ H.1g
    two x = cong (x H.·_) (sym (H.·IdR x)) ∙ Size.two x

abstract
    inner : (x : fst A₁₃) → isInKer project x → isInKer K.h x
    inner x t =
      let u = fst from-thirteen x
          v = fst K.h x
      in sym (retEq (fst pair) v) ∙ cong (invEq (fst pair))
        (sym (retEq (fst Split.equiv) u) ∙ cong (invEq (fst Split.equiv))
          (≡-× (earlier x) t ∙ sym (pres1 (snd Split.equiv)))
          ∙ retEq (fst Split.equiv) _ ∙ sym (pres1 (snd pair))) ∙ retEq (fst pair) _

    small₁₃ : Bound 2 (Ker E₁₃)
    small₁₃ l z = T.map (λ { (v , t) → v , λ i j p → kerGroup≡ E₁₃ (t i j p) })
      (image-via (λ z → fst z) (fst axis) (λ z → line (fst z) (snd z))
        (source-bound (fst axis) (fin-bound 2)) l z)

    small₁₄ : Bound 2 (Ker E₁₄)
    small₁₄ l z = T.map (λ { (v , t) → v , λ i j p → kerGroup≡ E₁₄ (t i j p) })
      (image-via (λ z → fst z) (fst P₁₄)
        (λ z → Fourteen.Current.preimage (7 , refl) (6 , refl) (fst z) (snd z))
        (source-bound (fst P₁₄) (Chart.bound 1 (Stem.G 6 19) (sixth-stem 19))) l z)

private
  abstract
    small : Bound 4 (Ker project)
    small l z = T.map (λ { (v , t) → v , λ i j p → kerGroup≡ project (cong fst (t i j p)) })
      (K.bound small₁₃ small₁₄ l (λ j → fst (z j) , inner (fst (z j)) (snd (z j))))

    onto : isSurjective project
    onto y =
      let u , t , r = Split.lift y
      in T.rec T.squash₁ (λ { (v , q) →
        let p = cong (fst (fst pair)) q ∙ secEq (fst pair) u
        in T.map (λ { (x , e) → x , cong (fst stable)
          (cong (λ w → fst (fst pair) (fst E₁₄ w)) e ∙ p) ∙ r })
          (Thirteen.exact v (sym (triangle v) ∙ cong (fst parity) p ∙ t)) })
        (fourteen (invEq (fst pair) u))

    earlier-lift : (y : fst S) → isInIm Lift.up y → Read.ZeroLift y
    earlier-lift y = T.map λ { (x , q) → fst Low.double x , Low.earlier x ,
      I.Classes.unpack 64 45 _ _ (I.through 19 0 25 (fst (iterate 29 10 10) x)) ∙ q }

  module Axes = GeneratedZeroLifts.At 6 0 project Low.hopf onto (sphere 25) Stem19.twice halves two
    using (all)
  module Test = Read.Given Low.full (Axes.all
    (earlier-lift _ (subst (isInIm Lift.up) (sym first) Lift.long))
    (earlier-lift _ (subst (isInIm Lift.up) (sym second) Lift.short)))

module Full = Test.Full 4 (chart 2 2 (fst (eighth-stem 11))) small
