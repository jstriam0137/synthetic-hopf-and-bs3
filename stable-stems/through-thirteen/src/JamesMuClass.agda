{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesMuClass where

-- A specified involution of π₁₆(S³) in the kernel of E².
-- Its first James invariant is independent of the ninth-stem lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat using (suc)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import ThreeByThree using (send; Period)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import MuClassification using (module Charts; K; SplitCharts; Candidate; exists)
open import StemSeven.RimRunJames using (extension)
open import ThirdJamesMark using (module L)
open import SuspensionComposition using (iterate)
open import JamesMuAxis using (axis; read; G; H; E²)
import JamesMuAxis as Axis
import JamesMuLift as Lifted
import JamesTest
import EtaTwoBottom
open IsGroupHom
open S using (∣_∣₂)

private
  u v : fst K
  u = (1 , tt) , (0 , tt)
  v = (0 , tt) , (1 , tt)

  module Binary {D F : Group₀} (e : GroupEquiv K D) (h : GroupHom D F)
      (first : isInKer h (fst (fst e) u)) where
    module B = GroupStr (snd F)
    f = compGroupHom (GroupEquiv→GroupHom e) h
    abstract
      cases : (w : fst K) → (fst f w ≡ B.1g) ⊎ (fst f w ≡ fst f v)
      cases ((0 , _) , (0 , _)) = inl (pres1 (snd f))
      cases ((1 , _) , (0 , _)) = inl first
      cases ((0 , _) , (1 , _)) = inr refl
      cases ((1 , _) , (1 , _)) = inr (pres· (snd f) u v
        ∙ cong (B._· fst f v) first ∙ B.·IdL _)
      cases ((suc (suc _) , ()) , _)
      cases (_ , (suc (suc _) , ()))

      selected : (y : fst D) → ¬ (fst h y ≡ B.1g) → fst f v ≡ fst h y
      selected y live with cases (invEq (fst e) y)
      ... | inl p = Empty.rec (live (sym (cong (fst h) (secEq (fst e) y)) ∙ p))
      ... | inr p = sym p ∙ cong (fst h) (secEq (fst e) y)

module Chosen (c : SplitCharts) where
  private
    e = Charts.twelve-three c
    abstract
      first : isInKer read (fst (fst e) u)
      first = cong (fst read) (Charts.mark c)
        ∙ cong (fst (iterate 13 2 2)) EtaTwoBottom.first ∙ pres1 (snd (iterate 13 2 2))
    module Mark = Binary e read first

  m = fst (fst e) v
  x = fst axis m
  q = fst read m

  abstract
    same : (m : Candidate) → q ≡ Lifted.q m
    same m = Mark.selected ∣ Candidate.μ₃ m ∣₂ (Lifted.live m)

    nonzero : ¬ (q ≡ 1π' 16)
    nonzero p = T.rec Empty.isProp⊥ (λ m → Lifted.live m (sym (same m) ∙ p)) exists

    james : (h : JamesTest.James) (p : JamesTest.Agreement h) → fst (L.H h 14) x ≡ q
    james h p = Axis.At.reads h p m

    live : ¬ (x ≡ 1π' 16)
    live z = T.rec Empty.isProp⊥ (λ { (h , p) → nonzero
      (sym (james h p) ∙ cong (fst (L.H h 14)) z ∙ pres1 (snd (L.H h 14))) }) extension

    twice : Period 2 G x
    twice = Axis.twice m

    double : isInKer E² x
    double = Axis.double m

    stable : isInKer (iterate 15 2 12) x
    stable = Axis.stable m
