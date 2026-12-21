{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthDoubleImage where

-- The image of E² on π₁₆(S³) has exponent three. Each double
-- from the Hopf summand of π₁₇(S⁴) lands in that image after E.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (two)
open import StemSeven.FourthStem using (q)
open import ThreeByThree using (send; Period)
open import HopfLiftDesuspension using (suspend-composite-at)
open import HopfKernel.Brunerie using (module Quaternionic)
open import SuspensionComposition using (iterate; module Post)
open import PrimaryFactor using (d; equation)
open import ThirteenFive using (A)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₄)
open import ThirteenThirdChart using (P; sixteen-three; first)
open import ThirteenComplete using (C₃)
open import TwoValueRetraction using (C₂)
open import TenthDescent using (onto-six; E₆)
import RimSeventeen as R
import StemSeven.EtaPre as Pre
import JamesMuPoint as M
open IsGroupHom
open S using (∣_∣₂)

Γ = compGroupHom R.E₃ E₄
post = compGroupHom R.A.post E₄

private
  module X = GroupStr (snd A)
  g = compGroupHom (GroupEquiv→GroupHom sixteen-three) Γ

  abstract
    odd : (j : fst C₃) → Period 3 C₃ j
    odd (0 , _) = refl
    odd (1 , _) = refl
    odd (2 , _) = refl
    odd (suc (suc (suc n)) , ())

    first-zero : (i : fst C₂) → isInKer g (i , (0 , tt))
    first-zero (0 , _) = pres1 (snd g)
    first-zero (1 , _) = cong (fst Γ) first ∙ M.double
    first-zero (suc (suc n) , ())

    chart : (u : fst P) → Period 3 A (fst g u)
    chart (i , j) = sym (homPresℤ· g (i , j) (pos 3))
      ∙ cong (fst g) (≡-× refl (odd j)) ∙ first-zero (pos 3 ℤ[ C₂ ]· i)

    private-third : (x : fst R.D) → Period 3 A (fst Γ x)
    private-third x = cong (λ z → pos 3 ℤ[ A ]· fst Γ z) (sym (secEq (fst sixteen-three) x))
      ∙ chart (invEq (fst sixteen-three) x)

  module At (v : S₊∙ 16 →∙ S₊∙ 6) where
    pre = Pre.With.At.by (suspMap 15 v) (S₊∙ 5)
    abstract
      moves : (a : π' 6 (S₊∙ 3)) → fst Γ (S.map (_∘∙ v) a) ≡
        fst pre (fst (iterate 5 2 2) a)
      moves = S.elim (λ _ → S.isSetPathImplicit) λ u →
        Post.natural 15 5 2 u 2 ∣ v ∣₂

      compare : pos 2 ℤ[ A ]· fst post (fst E₆ ∣ v ∣₂) ≡ fst Γ (S.map (_∘∙ v) d)
      compare = cong (pos 2 ℤ[ A ]·_) (cong ∣_∣₂ (suspend-composite-at 6 16 q (suspMap 15 v)))
        ∙ sym (homPresℤ· pre (fst Quaternionic.E ∣ q ∣₂) (pos 2))
        ∙ cong (fst pre) (sym equation) ∙ sym (moves d)

  abstract
    suspended : (v : π' 16 (S₊∙ 6)) → Period 3 A (pos 2 ℤ[ A ]· fst post (fst E₆ v))
    suspended = S.elim (λ _ → S.isSetPathImplicit) λ v →
      cong (pos 3 ℤ[ A ]·_) (At.compare v) ∙ private-third (S.map (_∘∙ v) d)

abstract
  double : (x : fst R.B) → Period 3 A (pos 2 ℤ[ A ]· fst post x)
  double x = T.rec (X.is-set _ _) (λ { (v , t) →
    cong (λ z → pos 3 ℤ[ A ]· (pos 2 ℤ[ A ]· fst post z)) (sym t)
      ∙ suspended v }) (onto-six x)

  cancel : (x : fst A) → Period 2 A x → Period 3 A x → x ≡ X.1g
  cancel x p q₃ = sym (snd (two 1) A x q₃) ∙ cong (pos 2 ℤ[ A ]·_) p ∙ rUnitℤ· A (pos 2)

  drop : (x : fst R.D) → Period 2 R.D x → isInKer Γ x
  drop x p = cancel (fst Γ x) (send {n = 2} Γ x p) (private-third x)

abstract
  third : (x : fst R.D) → Period 3 A (fst Γ x)
  third = private-third
