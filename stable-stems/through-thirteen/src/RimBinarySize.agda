{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBinarySize where

-- π₁₆ of the second James fibre is bounded before any doubling.
-- The two axes and their mixed term cost at most 64 values. The
-- cofiber of these axes sees at most eight more cosets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import StemSeven.JamesReading using (module M)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import RimDirection using (F; J₂; δ; module Relative)
open import RimPairConnected using (module Pair; connected; high)
open import SuspendedClasses using (pointed)
import FibreConeExcision as Ex
import RimSphere
import RimBinaryTop
import RimBinaryWedge

module At (v : S₊∙ 10 →∙ M.Q.fib) (cw : isConnectedFun 13 (fst (Pair.f v))) where
  private
    h = Pair.f v
    module B = Ex.Attachment 15 7 10 refl connected h (isConnectedFunSubtr 11 2 _ cw)
    collapse = π'∘∙Hom 15 B.j
    c : isConnected 14 (typ B.Y)
    c = isConnectedCofib 12 {f = fst h} cw

    extend : typ RimSphere.Q → typ B.Y
    extend (P.inl _) = P.inl tt
    extend (P.inr x) = P.inr x
    extend (P.push z i) = P.push (P.inl z) i

    out : RimSphere.Q →∙ B.Y
    out = extend , refl
    q = π'∘∙Hom 15 out

    abstract
      triangle : (x : fst F) → fst q (fst (π'∘∙Hom 15 Pair.j) x) ≡ fst collapse x
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
        pointed (isConnectedSubtr 3 11 c) (out ∘∙ (Pair.j ∘∙ u)) (B.j ∘∙ u) refl

  abstract
    upper : ImageBound 8 (fst collapse)
    upper = image-via (fst collapse) (fst q)
      (λ x → T.∣ fst (π'∘∙Hom 15 Pair.j) x , triangle x ∣₁) (RimBinaryTop.Into.bound c out)

    size : Bound 512 (fst F)
    size = extension-from-lift idGroupHom collapse {m = 8} {n = 64}
      (fst (π'∘∙Hom 15 h)) upper B.kernel (RimBinaryWedge.bound h)

abstract
  fibre : Bound 512 (fst F)
  fibre = T.rec (isPropBound 512 (fst F)) (λ { (v , cw) → At.size v cw }) high

  boundary : ImageBound 512 (fst δ)
  boundary l f = fibre l (fst δ ∘ f)
