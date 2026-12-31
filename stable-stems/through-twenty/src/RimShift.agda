{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimShift where

-- A multiple of the right axis has a lift one dimension higher.
-- Compose that lift with the suspended class on S⁹. Its
-- realization on the five-sphere desuspends after doubling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupEquiv; makeIsGroupHom; GroupEquiv→GroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesReading using (module M)
open import StemSeven.PrimaryAssembly using (james-nonzero)
open import StemSeven.FourthStem using (q; chart; two-cosets)
open import StemSeven.SixOdd using (two-zero)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import UnstableClient using (ten-four; fourth-stem; double-injective)
open import ThreeByThree using (send; Period)
import StemSeven.SixKernel as Six
import StemSeven.JamesDescent as D
import StemSeven.EtaPre as Pre
import JamesInvariant
import RimSuspendedCorrection
open IsGroupHom
open ST using (∣_∣₂)

module Bound = JamesInvariant.Loop.On M.bottom
module Lo = Bound.At 9
module Hi = Bound.At 16
G = π'Gr 18 (S₊∙ 5)
E₄ = suspMapπ'Hom {A = S₊∙ 4} 17
module V = M.InDegree 17
F = π'Gr 16 M.Q.fib
J₂ = π'Gr 17 M.stage
Adjust : fst F → Type₀
Adjust y = T.∥ Σ[ x ∈ fst J₂ ] (fst Hi.δ x ≡ y) × isInIm E₄ (pos 2 ℤ[ G ]· fst V.realize x) ∥₁

private
  module A = Six.Lower q chart (fourth-stem 1)
  module U = M.InDegree 10
  H = π'Gr 11 (S₊∙ 5)
  E = suspMapπ'Hom {A = S₊∙ 4} 10
  T₀ = π'Gr 9 (S₊∙ 4)
  F₀ = π'Gr 9 M.Q.fib
  C = ℤGroup/_
  P = DirProd (C 24) (C 3)

  abstract
    small : (v : fst P) → Period 24 P v
    small (u , v) = ≡-× (homPresℤ· l (u , v) (pos 24) ∙ Chart.period 23 (C 24) idGroupEquiv u)
      (homPresℤ· r (u , v) (pos 24) ∙ multiply (C 3) v 8 3 ∙
        cong (pos 8 ℤ[ C 3 ]·_) (Chart.period 2 (C 3) idGroupEquiv v) ∙ rUnitℤ· (C 3) (pos 8))
      where
      l : GroupHom P (C 24)
      l = fst , makeIsGroupHom (λ _ _ → refl)
      r : GroupHom P (C 3)
      r = snd , makeIsGroupHom (λ _ _ → refl)

    ten : (v : fst T₀) → Period 24 T₀ v
    ten v = cong (pos 24 ℤ[ T₀ ]·_) (sym (secEq (fst ten-four) v))
      ∙ send {n = 24} (GroupEquiv→GroupHom ten-four) _ (small (invEq (fst ten-four) v))

    lift-24 : (v : fst F₀) → isInIm Lo.δ (pos 24 ℤ[ F₀ ]· v)
    lift-24 v = Lo.exact-next _ (homPresℤ· (M.Q.fib→A 9) v (pos 24) ∙ ten _)

    two : (x : fst H) → isInIm E (pos 2 ℤ[ H ]· x)
    two x = T.map (λ { (v , t) → fst Six.first v , isInjective→isMono D.double double-injective
      (t ∙ sym (homPresℤ· D.double x (pos 2))) })
      (A.descent 2 (two-zero (two-cosets james-nonzero)) x)

module Correction (n : ℕ) = RimSuspendedCorrection.Degree.By n (Bound.At.δ (2 Cubical.Data.Nat.Base.+ n))
  Lo.δ Bound.natural two lift-24

abstract
  correct : (v : S₊∙ 10 →∙ M.Q.fib) (z : π' 17 (S₊∙ 10)) →
    Adjust (pos 24 ℤ[ F ]· fst (π'∘∙Hom 16 v) z)
  correct = Correction.correct 14 (λ z →
    T.∣ invEq (fst (Stem.step 7 0)) z , secEq (fst (Stem.step 7 0)) z ∣₁)
