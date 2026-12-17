{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenThree where

-- The two suspended classes, a lift through the James map and the
-- marked odd product attain the full twelve-torsion of π₁₅(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; isMono; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; isInjective→isMono; invGroupEquiv)
open import SevenFibreHopf using (module Adj)
open import LowClassification using (thirteen-five)
open import MuClassification using (twelve-two)
open import ThreeImage using (E₂; module JamesLift)
open import TenthSuspensions using (A)
open import TwelveTorsionChart using (Bits; Small; Lower; module Count; module Saturated)
import ThirdDoubleSuspension as Suspension
import MarkedThirdProduct as Product
import JamesTwoInjective as First
import StemSeven.RimRunJames as Pairs
import JamesTest
import TenthComplete

private
  open IsGroupHom
  module L = Adj (S₊∙ 2) 11
  module R = Adj (S₊∙ 4) 11

  module At (h : JamesTest.James) (p : JamesTest.Agreement h)
      (c : JamesLift.Choice) (two : GroupEquiv Bits (A 2))
      (five : GroupEquiv Lower (A 5)) where
    module J = First.On h p
    e = compGroupHom (GroupEquiv→GroupHom two) E₂
    read = compGroupHom R.up (GroupEquiv→GroupHom (invGroupEquiv thirteen-five))
    H = compGroupHom L.down (compGroupHom (J.F.A→B 11) read)
    f = compGroupHom Suspension.double (GroupEquiv→GroupHom (invGroupEquiv five))

    abstract
      mono : isMono e
      mono {x} {y} q = sym (retEq (fst two) x)
        ∙ cong (invEq (fst two)) (isInjective→isMono E₂ First.injective q) ∙ retEq (fst two) y

      inject : isMono f
      inject {x} {y} q = isInjective→isMono Suspension.double Suspension.injective
        (sym (secEq (fst five) (fst Suspension.double x))
          ∙ cong (fst (fst five)) q ∙ secEq (fst five) (fst Suspension.double y))

      zero : (a : fst Bits) → isInKer H (fst e a)
      zero a = cong (fst read) (cong (fst (J.F.A→B 11))
        (cong (fst L.down) (sym (J.triangle x)) ∙ Iso.ret (fst L.adj) _)
        ∙ J.F.Im-fib→A⊂Ker-A→B 11 _ T.∣ fst (J.U.A→B 11) x , refl ∣₁)
        ∙ pres1 (snd read)
        where
        x : fst (A 2)
        x = fst (fst two) a

      hit : fst H (JamesLift.ε′ c) ≡ (1 , tt)
      hit = cong (λ z → fst read (fst (J.F.A→B 11) z))
          (Iso.ret (fst L.adj) (fst JamesLift.read (fst c)))
        ∙ cong (invEq (fst thirteen-five)) (JamesLift.marked h p c) ∙ retEq (fst thirteen-five) (1 , tt)

    module Classes = Count (π'-comm 11 {A = S₊∙ 3}) e mono H zero (JamesLift.ε′ c) hit
      Product.mark Product.three Product.nonzero

    module Result = Saturated f inject Suspension.twelve Classes.family Classes.distinct

abstract
  thirteen-three : T.∥ GroupEquiv Small (A 3) ∥₁
  thirteen-three = T.rec2 T.squash₁ (λ { (h , p) c →
    T.map2 (At.Result.chart h p c) twelve-two TenthComplete.Lower.five }) Pairs.extension JamesLift.exists
