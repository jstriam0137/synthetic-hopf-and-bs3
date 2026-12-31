{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimRealization where

-- The two suspensions of the James reading are induced by an
-- actual map ΩJ₂(S⁴) → Ω⁴S⁷. This is the second readout of the
-- same corrected bracket used by the Moore detector.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open IsGroupHom
open import StemSeven.JamesReading using (module M)
open import IteratedReadout using (Ω⁴; up; up⁴; inject⁴; module Twice; module Unit; module At)
open import FifthRimMoore using (compose; Y)

module R = Twice (S₊∙ 5) (idfun∙ (S₊∙ 7))
read = Ω→ (Ω→ R.read) ∘∙ Ω→ M.read
Z = Ω⁴ (S₊∙ 7)

module Degree (n : ℕ) where
  module A = M.InDegree (suc n)
  module B = R.In (suc (suc n))
  G = π'Gr n Y
  U = π'Gr (suc (suc (suc (suc n)))) (S₊∙ 7)
  E² = B.E
  realize = compGroupHom (up M.stage n) A.realize
  r = π'∘∙Hom n read
  private
    u = π'∘∙Hom n (Ω→ M.read)
    v = π'∘∙Hom (suc n) M.read

  abstract
    formula : (x : fst G) → fst (up⁴ (S₊∙ 7) n) (fst r x) ≡ fst E² (fst realize x)
    formula x = cong (fst (up⁴ (S₊∙ 7) n)) (compose n (Ω→ (Ω→ R.read)) (Ω→ M.read) x)
      ∙ R.double n (fst u x) ∙ cong (fst B.result)
        (cong (fst (up (S₊∙ 5) (suc n))) (At.natural M.read n x)
          ∙ Unit.bot (S₊∙ 4) (suc n) (fst v (fst (up M.stage n) x)))
      ∙ identity (fst E² (fst realize x))
      where
      identity : (w : fst U) → fst (π'∘∙Hom (suc (suc (suc (suc n)))) (idfun∙ (S₊∙ 7))) w ≡ w
      identity = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-idʳ g)

    null : (x : fst G) → isInKer E² (fst realize x) → isInKer r x
    null x t = inject⁴ (S₊∙ 7) n (fst r x) (formula x ∙ t)
