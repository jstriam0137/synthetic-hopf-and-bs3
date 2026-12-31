{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CoprimeCyclic where

-- A marked Chinese remainder isomorphism. The single cyclic
-- generator maps to the two chosen generators, in their given order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; idGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.CyclicPower as Power
import BoundaryInjection
import CyclicAxes
open IsGroupHom

module At (a b : ℕ) (u : Inverse (2 + a) (2 + b)) where
  private
    m = 2 + a
    n = 2 + b
    k = suc b + suc a · n
    M = ℤGroup/ m
    N = ℤGroup/ n
    P = DirProd M N
    G = ℤGroup/ (m · n)
    module A = GroupStr (snd M)
    module B = GroupStr (snd N)
    module H = GroupStr (snd P)
    module D = GroupStr (snd G)
    module X = CyclicAxes.With a b {P} idGroupEquiv
    module I = Iso (Iso-Fin×Fin-Fin· {m} {n})

    e : fst P
    e = fone , fone
    p : GroupHom P M
    p = fst , makeIsGroupHom λ _ _ → refl
    q : GroupHom P N
    q = snd , makeIsGroupHom λ _ _ → refl

    abstract
      left-period : pos m ℤ[ M ]· fone ≡ A.1g
      left-period = Chart.period (suc a) M idGroupEquiv fone

      right-period : pos n ℤ[ N ]· fone ≡ B.1g
      right-period = Chart.period (suc b) N idGroupEquiv fone

      period : pos (m · n) ℤ[ P ]· e ≡ H.1g
      period = ≡-×
        (homPresℤ· p e (pos (m · n)) ∙ cong (λ j → pos j ℤ[ M ]· fone) (·-comm m n)
          ∙ multiply M fone n m ∙ cong (pos n ℤ[ M ]·_) left-period ∙ rUnitℤ· M (pos n))
        (homPresℤ· q e (pos (m · n))
          ∙ multiply N fone m n ∙ cong (pos m ℤ[ N ]·_) right-period ∙ rUnitℤ· N (pos m))

    f : GroupHom G P
    f = Power.Generated.hom P e k period

    i = fst u
    x : fst G
    x = pos i ℤ[ G ]· (pos n ℤ[ G ]· fone)
    y : fst G
    y = D.inv x D.· fone

    abstract
      one : fst f fone ≡ e
      one = H.·IdR e

      left : fst f x ≡ X.left
      left = homPresℤ· f (pos n ℤ[ G ]· fone) (pos i)
        ∙ cong (pos i ℤ[ P ]·_) (homPresℤ· f fone (pos n) ∙ cong (pos n ℤ[ P ]·_) one)
        ∙ ≡-×
          (homPresℤ· p (pos n ℤ[ P ]· e) (pos i)
            ∙ cong (pos i ℤ[ M ]·_) (homPresℤ· p e (pos n)) ∙ snd u M fone left-period)
          (homPresℤ· q (pos n ℤ[ P ]· e) (pos i)
            ∙ cong (pos i ℤ[ N ]·_) (homPresℤ· q e (pos n) ∙ right-period) ∙ rUnitℤ· N (pos i))

      right : fst f y ≡ X.right
      right = pres· (snd f) (D.inv x) fone
        ∙ cong₂ H._·_ (presinv (snd f) x ∙ cong H.inv left) one
        ∙ ≡-× (A.·InvL fone) (cong (B._· fone) (sym (B.·IdR (B.inv B.1g)) ∙ B.·InvL B.1g)
          ∙ B.·IdL fone)

    module Representatives = X.Lifts f x y left right

    onto : isSurjective f
    onto z = T.∣ Representatives.choose z , Representatives.section z ∣₁

    module Full = BoundaryInjection.At {n = m · n} f (Chart.bound k G idGroupEquiv)
      I.inv (λ {r} {s} eq → sym (I.sec r) ∙ cong I.fun eq ∙ I.sec s) (λ r → onto (I.inv r))

  chart : GroupEquiv G P
  chart = BijectionIsoToGroupEquiv (bijIso f Full.injective onto)

  abstract
    at-one : fst (fst chart) fone ≡ (fone , fone)
    at-one = one

    -- The pointed chart determines the image of every multiple of 1.
    at-multiple : (r : ℕ) → fst (fst chart) (pos r ℤ[ G ]· fone)
      ≡ pos r ℤ[ P ]· (fone , fone)
    at-multiple r = homPresℤ· f fone (pos r) ∙ cong (pos r ℤ[ P ]·_) at-one
