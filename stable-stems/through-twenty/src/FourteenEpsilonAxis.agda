{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenEpsilonAxis where

-- ε₃ν₁₁² is detected by the first James invariant. Precomposing
-- the generator of π₁₁(S⁵) with ν₁₁² realizes the image of ν₆³
-- under the injective quaternionic homomorphism to π₁₇(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (iterate; module Post)
open import HopfLiftDesuspension using (suspend-composite-at)
open import UnstableClient using (eleven-five)
open import LowProducts using (ν)
open import ThirdJamesMark using (module L)
import StemSeven.EtaPre as Pre
open import StemSeven.FourthStem using (q)
import TwelfthQuaternionicTest as Q
import LowClassification as Low
import JamesTest
import MuClassification as M
import MuProduct as Mu
import NineClassification as Nine
import SplitKernel
open IsGroupHom
open S using (∣_∣₂)

G = π'Gr 16 (S₊∙ 3)
A = π'Gr 16 (S₊∙ 5)
β = ν 5 ∘∙ ν 8
pre = Pre.With.At.by β (S₊∙ 3)
test = Pre.With.At.by β (S₊∙ 5)
x = fst pre Low.generator
y = fst test (fst (fst eleven-five) (1 , tt))

private
  u = ν 1 ∘∙ (ν 4 ∘∙ ν 7)
  R = iterate 14 5 5
  g = suspMap 6 q ∘∙ ν 3

  abstract
    stable : fst R ∣ u ∣₂ ≡ Mu.ν³
    stable = Post.natural 14 8 5 (ν 1) 5 ∣ ν 4 ∘∙ ν 7 ∣₂
      ∙ cong (fst (π'∘∙Hom 19 (ν 6))) (Post.natural 14 11 8 (ν 4) 5 ∣ ν 7 ∣₂)

    detects : (c : M.Candidate) → ¬ (Mu.ν³ ≡ 1π' 20)
    detects c p = let e = Nine.stable c in snotz (sym (cong (λ z → fst (fst z))
      (sym (retEq (fst e) (GroupStr.1g (snd SplitKernel.Cube)))
        ∙ cong (invEq (fst e)) (pres1 (snd e) ∙ sym p ∙ sym (Mu.cube-axis c))
        ∙ retEq (fst e) SplitKernel.a₁)))

    live : ¬ (∣ u ∣₂ ≡ 1π' 15)
    live p = T.rec Empty.isProp⊥ (λ c → detects c
      (sym stable ∙ cong (fst R) p ∙ pres1 (snd R))) M.exists

    image : fst Q.include ∣ u ∣₂ ≡ fst test ∣ g ∣₂
    image = cong ∣_∣₂ (suspend-composite-at 6 15 q (suspMap 14 u))
      ∙ cong (fst (π'∘∙Hom 16 (suspMap 6 q)))
        (Post.natural 14 8 5 (ν 1) 2 ∣ ν 4 ∘∙ ν 7 ∣₂
          ∙ cong (fst (π'∘∙Hom 16 (ν 3))) (Post.natural 14 11 8 (ν 4) 2 ∣ ν 7 ∣₂))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc (suspMap 6 q) (ν 3) (ν 6 ∘∙ ν 9))
        ∙ cong (g ∘∙_) (sym (suspend-composite-at 12 15 (ν 5) (ν 8))))

    on-g : ¬ (fst test ∣ g ∣₂ ≡ 1π' 17)
    on-g t = live (Q.injective _ (image ∙ t))

    mark : fst (fst eleven-five) (1 , tt) ≡ ∣ g ∣₂
    mark = choose (invEq (fst eleven-five) ∣ g ∣₂) (secEq (fst eleven-five) ∣ g ∣₂)
      where
      choose : (i : _) → fst (fst eleven-five) i ≡ ∣ g ∣₂ → fst (fst eleven-five) (1 , tt) ≡ ∣ g ∣₂
      choose (0 , _) t = Empty.rec (on-g (cong (fst test) (sym t ∙ pres1 (snd eleven-five)) ∙ pres1 (snd test)))
      choose (1 , _) t = t
      choose (2 , ())

abstract
  nonzero : ¬ (y ≡ 1π' 17)
  nonzero p = on-g (sym (cong (fst test) mark) ∙ p)

  james : (h : JamesTest.James) (p : JamesTest.Agreement h) → fst (L.H h 15) x ≡ y
  james h p = L.Right.natural 15 9 β h Low.generator ∙ cong (fst test) (Low.James.detects h p)
