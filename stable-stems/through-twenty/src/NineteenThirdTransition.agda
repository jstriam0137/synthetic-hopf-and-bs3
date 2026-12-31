{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdTransition where

-- Determine the two maps from the preceding charts. Corrections
-- in the old four-cycle force the next James image into the
-- Klein plane. The following suspension has only one possible bit.

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ThreeByThree using (send; Period)
open import SeventeenJamesKernel using (basis)
open import ReflectingJamesReadout using (james; comparison)

private module NineteenThirdHalves where
  -- Two successive Moore lifts in degree 21 with zero
  -- postcomposition by η₃ after suspension.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Fin using (fzero; fone)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import ThirteenLow using (module Hopf)
  open import EpsilonSigma using (next)
  open import MooreHalfComposition using (module At)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import SuspendedEtaChain using (η₃; four-three-square)
  open import JamesMuInput using (choice)
  open import JamesMuPoint using (m)
  open import MuClassification using (module Charts)
  open import FifteenFifthInclusion using (x)
  open import SixteenLowCharts using (module Axes)
  open import SplitKernel using (e₁; e₂)
  open import MooreHalfComparison using (module A; module B; module Target)
  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import MooreHalfComposition using (module Along)
  open import MooreHalfNullity using (module AtDegree; module Extend)
  open import ThirdFirstSuspensions using (six; fourteen)
  open AtDegree james 18 using (HalfNull)
  import MooreJamesThird as Moore
  open ST using (∣_∣₂)

  private
    module X = GroupStr (snd A.G)
    E₂ = suspMapπ'Hom {A = S₊∙ 2} 17
    E₃ = suspMapπ'Hom {A = S₊∙ 3} 17
    module First = Along james 3 18
    module Second = Along james 11 18

    abstract
      first : (w : π' 18 (S₊∙ 3)) →
        fst E₂ (ST.map (HopfMap ∘∙_) w) ≡ First.product ∣ η₃ ∣₂ (fst E₃ w)
      first = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
        (suspend-composite-at 2 17 HopfMap g)

      second : (w : fst B.G) → Second.product w ∣ σ 3 ∣₂ ≡ fst next w
      second = ST.elim (λ _ → ST.isSetPathImplicit) λ g → refl

      two-eta : Period 2 A.G ∣ η₃ ∣₂
      two-eta = cong (∣ η₃ ∣₂ X.·_) (X.·IdR ∣ η₃ ∣₂) ∙ four-three-square ∣ η₃ ∣₂

      two-mu : Period 2 B.G m
      two-mu = send {n = 2} (GroupEquiv→GroupHom (Charts.twelve-three choice)) (fzero , fone) refl

      exists : (n : ℕ) (v : fst (At.G james n)) → Period 2 (At.G james n) v → T.∥ At.Half james n v ∥₁
      exists n v t = T.rec T.squash₁ (λ p → Moore.On.Degree.exists james p n v t) comparison

  abstract
    short : T.∥ HalfNull (fst basis e₁) ∥₁
    short = T.map (λ z → subst HalfNull (sym (Axes.first ∙ first x))
      (Extend.extend james 3 18 ∣ η₃ ∣₂ (z , six (fst z)) (fst E₃ x)))
      (exists 3 ∣ η₃ ∣₂ two-eta)

    long : T.∥ HalfNull (fst basis e₂) ∥₁
    long = T.map (λ z → subst HalfNull (second m ∙ sym Axes.second)
      (Extend.extend james 11 18 m (z , fourteen (fst z)) ∣ σ 3 ∣₂))
      (exists 11 m two-mu)

open import Cubical.Foundations.Prelude hiding (lower)
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SixteenFourthSplitting using (E²)
open import SixteenLowCharts using (twenty-one-five)
open import SeventeenLowMarked using (twenty-three; half; third)
open import SeventeenFifthMarked using (twenty-two-five; plane)
open import SplitKernel using (Klein; e₁; e₂)
open import KleinByKlein using (Model)
open import PlaneExtension using (exhaust; marked)
open import PlaneExchange using (a; b; c)
open import EighteenFourthLine using (three-keys)
open import EighteenThirdLift using (module Bit; module On)
open import EighteenThirdKernel using () renaming (G to V)
open import EighteenThirdIntegral using (exponent)
open import JamesTest using (Agreement)
open import MooreHalfNullity using (module AtDegree)
open NineteenThirdHalves using (short; long)
open import ThirdEtaAction using (post)
import ThirdEtaAction as Eta
import EighteenThirdKernel as Prev
import EighteenThirdInput as Input
import CyclicPlaneKernel as Axis
import PlaneExchange
open IsGroupHom

G = π'Gr 21 (S₊∙ 3)
p = compGroupHom (Input.At.lower twenty-three) (post 19)
q = post 20
z = fst q (fst p b)
small = Bound 16 (fst Bit.group)
Correction = T.∥ Σ[ t ∈ fst Model ] (pos 2 ℤ[ Model ]· t ≡ Axis.half) × isInKer p t ∥₁
Cases = (x : fst V) → T.∥ (isInKer q x) ⊎ (fst q x ≡ z) ∥₁
Conclusions = Correction × (isInKer q (fst p c) × Cases)

private
  open AtDegree james 18 using (HalfNull)
  module B = GroupStr (snd V)

  module With (bound : small) (r : Agreement james)
    (s : HalfNull (fst basis e₂)) (t : HalfNull (fst basis e₁)) where
    module A = On james r twenty-three (half , third)
      (Prev.On.With.mono james r twenty-three twenty-two-five plane)
    x = fst (fst s)
    y = fst (fst t)
    module M = A.Marked x y (fst (snd (fst s))) (fst (snd (fst t)))
      (snd (snd (fst s))) (snd (snd (fst t)))
    forget : GroupHom Bit.group V
    forget = fst , makeIsGroupHom (λ _ _ → refl)
    f = compGroupHom M.map forget
    e = exhaust three-keys bound M.map (snd M.lower)
    H = A.K.H
    abstract
      mono : isInjective f
      mono u w = snd M.lower u (kerGroup≡ Bit.scale w)

      one : fst f a ≡ x
      one = cong ((x B.· B.1g) B.·_) (B.·IdL _) ∙ B.·IdR _ ∙ B.·IdR _

      two : fst f b ≡ y
      two = B.·IdL _ ∙ B.·IdR _ ∙ B.·IdR _

      three : fst f c ≡ fst p b
      three = B.·IdL _ ∙ B.·IdL _ ∙ B.·IdR _

      middle : fst f Axis.half ≡ fst p c
      middle = homPresℤ· f a (pos 2) ∙ cong (pos 2 ℤ[ V ]·_) one
        ∙ snd (snd (fst s)) ∙ sym (Eta.At.square 18 (fst basis e₂)) ∙ cong (fst (post 19)) (sym third)

      off : (v : fst Model) → isInKer H (fst p v)
      off v = A.K.U.annihilate (fst A.D.inclusion v)

      live : ¬ isInKer H (fst f b)
      live u = snotz (cong (λ w → fst (fst w)) (sym (retEq (fst twenty-one-five) e₁)
        ∙ cong (invEq (fst twenty-one-five))
          (sym (fst (snd (fst t))) ∙ cong (fst H) (sym two) ∙ u ∙ sym (pres1 (snd twenty-one-five)))
        ∙ retEq (fst twenty-one-five) _))

      all : (v : fst V) → Period 4 V v → Σ[ i ∈ fst Model ] fst f i ≡ v
      all v h = invEq (fst e) (v , h) , sym (cong fst (marked three-keys bound M.map
        (snd M.lower) (invEq (fst e) (v , h)))) ∙ cong fst (secEq (fst e) (v , h))

    module W = PlaneExchange.At f mono p H q middle three off live
      (cong (fst q) one ∙ snd s) (cong (fst q) two ∙ snd t)
    abstract
      cases : Cases
      cases v = over (all (pos 3 ℤ[ V ]· v) (sym (multiply V v 4 3) ∙ exponent v))
        where
        over : (Σ[ i ∈ fst Model ] fst f i ≡ pos 3 ℤ[ V ]· v) →
          T.∥ isInKer q v ⊎ (fst q v ≡ z) ∥₁
        over (i , t) = T.∣ subst (λ u → (u ≡ 1π' 22) ⊎ (u ≡ z))
          (cong (fst q) t ∙ Eta.At.triple 20 v) (W.cases i) ∣₁

      correction : Correction
      correction = W.correction order T.∣ all (fst p a) (multiply V (fst p a) 2 2
        ∙ cong (pos 2 ℤ[ V ]·_) order ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· V (pos 2)) ∣₁
        where
        order : Period 2 V (fst p a)
        order = Eta.At.two 19 (fst A.D.R.lower a)

      result : Conclusions
      result = correction , W.killed , cases

abstract
  result : small → Conclusions
  result h = T.rec (Cubical.Foundations.HLevels.isProp× T.squash₁
    (Cubical.Foundations.HLevels.isProp× (ST.squash₂ _ _) (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)))
    (λ p → T.rec2 (Cubical.Foundations.HLevels.isProp× T.squash₁
      (Cubical.Foundations.HLevels.isProp× (ST.squash₂ _ _) (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)))
      (With.result h p) long short) comparison
