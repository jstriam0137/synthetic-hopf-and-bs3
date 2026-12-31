{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthFirstParity where

-- Two suspensions of η₇σ₈ν₁₅ are killed by two, hence so is the
-- class itself. Every involution in C₅₀₄ has zero parity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import LowProducts using (η; ν)
open import ThreeByThree using (send; Period)
open import StemSeven.FourthStem using (q)
open import SuspensionComposition using (module Post)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
import StemSeven.EtaPre as Pre
import NineWhitehead as W
import FourteenFifthKernelMark as Mark
import FourteenFifthBinary as Axis
import InvolutionRoots as R
import HigherStems.EtaPrimary as Eta
import ElevenSevenKernel as K
open import StableStems.SeventhRange using () renaming (projection to σ)
open import BS3OctonionicProjection using (projection)
open import SplitKernel using (C₂; e₁; e₂)
open import Cubical.Data.Nat using (snotz)
open IsGroupHom
open S using (∣_∣₂)

private
  module P = Axis.P
  module F = GroupStr (snd C₂)
  module X = GroupStr (snd Mark.Bit.group)
  chart = All.eighteen-seven complete
  v = invEq (fst chart) ∣ Mark.a ∣₂
  pre = Pre.With.At.by (ν 11) (S₊∙ 9)
  left = Pre.With.At.by (σ 0) (S₊∙ 9)
  bit : (i : fst C₂) → Period 2 C₂ i
  bit = ℤ/2-elim {A = Period 2 C₂} refl refl

  abstract
    order : Period 2 K.A ∣ Mark.a ∣₂
    order = K.injective _ (homPresℤ· K.double ∣ Mark.a ∣₂ (pos 2)
      ∙ cong (pos 2 ℤ[ π'Gr 19 (S₊∙ 9) ]·_)
        (Post.natural 17 14 6 (η 4 ∘∙ projection) 2 ∣ ν 10 ∣₂ ∙ cong (fst pre) W.desuspend)
      ∙ send {n = 2} pre W.ησ (send {n = 2} left ∣ η 6 ∣₂ (Eta.two-η 6)))
      where
      NineWhiteheadTarget : Cubical.Algebra.Group.Base.Group₀
      NineWhiteheadTarget = π'Gr 19 (S₊∙ 9)

    even : fst P.parity (snd v) ≡ F.1g
    even = cong (fst P.parity) (sym (snd r)) ∙ homPresℤ· P.parity (fst r) (pos 2)
      ∙ bit (fst P.parity (fst r))
      where
      order-v : Period 2 P.N (snd v)
      order-v = cong snd (send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv chart)) ∣ Mark.a ∣₂ order)
      r : Σ[ x ∈ fst P.N ] pos 2 ℤ[ P.N ]· x ≡ snd v
      r = R.cyclic 126 503 refl (snd v) order-v

    formula : Mark.mark ≡ fst (fst Axis.binary) (fst P.reduce v)
    formula = Axis.Mark.formula v

    test : fst v ≡ (1 , tt)
    test = ℤ/2-elim {A = λ i → fst v ≡ i → fst v ≡ (1 , tt)}
      (λ p → Empty.rec (Mark.nonzero
        (formula ∙ cong (fst (fst Axis.binary)) (≡-× p even) ∙ pres1 (snd Axis.binary))))
      (λ p → p) (fst v) refl

second = fst (fst Axis.binary) e₂

abstract
  first : Mark.mark ≡ fst (fst Axis.binary) e₁
  first = formula ∙ cong (fst (fst Axis.binary)) (≡-× test even)

  nonzero : ¬ (second ≡ X.1g)
  nonzero p = snotz (cong (λ u → fst (snd u))
    (sym (retEq (fst Axis.binary) e₂)
      ∙ cong (invEq (fst Axis.binary)) (p ∙ sym (pres1 (snd Axis.binary)))
      ∙ retEq (fst Axis.binary) _))

  separate : ¬ (second ≡ Mark.mark)
  separate p = snotz (cong (λ u → fst (snd u))
    (sym (retEq (fst Axis.binary) e₂) ∙ cong (invEq (fst Axis.binary)) (p ∙ first)
      ∙ retEq (fst Axis.binary) e₁))
