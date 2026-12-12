{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableJamesPower where

-- The image of π₁₁(J₂ S⁴) in π₁₁(S⁸) has exponent two.
-- The collapse kills the third attachment, so its value is
-- determined by the realized class modulo the bottom sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; invEq; retEq; secEq)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemSeven.JamesCyclicImage using (module Argument)
open import StemSeven.JamesLiftable using (third-collapse-zero)
import StemSeven.JamesReading as J
import StemSeven.JamesInteger as I
import StemSeven.JamesKernel as K
import StemSeven.JamesResidual as R
import StemSeven.JamesDescent as D
import StemSeven.JamesTop as Top
import StemSeven.JamesBound

A = π'Gr 10 J.stage
B = π'Gr 10 (S₊∙ 8)
Z = π'Gr 11 (S₊∙ 5)
project = J.Q.A→B 10
realize = compGroupHom K.switch Top.Real.realize

private
  open IsGroupHom
  c : J.stage ≃∙ Top.J₂.stage
  c = idEquiv _ , snd J.identity
  e = fst (π'Iso 10 c)

  module Double {X Y : Group₀} (f : GroupHom X Y) (small : ImageBound 2 (fst f)) where
    module V = GroupStr (snd Y)
    module U = GroupStr (snd X)
    abstract
      square : (x : fst X) → isInKer f (pos 2 ℤ[ X ]· x)
      square x = T.rec (V.is-set _ _) (λ { (l , p) →
        choose {l = l} (D.Tiny.repeated (l fzero) (l fone) (l flast)) p }) (small 3 g)
        where
        g : Fin 3 → fst X
        g (0 , _) = U.1g
        g (1 , _) = x
        g (2 , _) = x U.· x
        g (suc (suc (suc _)) , p) = Empty.rec p
        trivial : fst f x ≡ V.1g → isInKer f (pos 2 ℤ[ X ]· x)
        trivial p = homPresℤ· f x (pos 2) ∙ cong (pos 2 ℤ[ Y ]·_) p ∙ rUnitℤ· Y (pos 2)
        choose : {l : Fin 3 → Fin 2} →
          (l fzero ≡ l fone) Cubical.Data.Sum.Base.⊎
            ((l fone ≡ l flast) Cubical.Data.Sum.Base.⊎ (l fzero ≡ l flast)) →
          ((i j : Fin 3) → l i ≡ l j → fst f (g i) ≡ fst f (g j)) →
          isInKer f (pos 2 ℤ[ X ]· x)
        choose (inl a) p = trivial (sym (p fzero fone a) ∙ pres1 (snd f))
        choose (inr (inl a)) p = trivial (GroupTheory.·CancelL Y (fst f x)
          (sym (pres· (snd f) x x) ∙ sym (p fone flast a) ∙ sym (V.·IdR _)))
        choose (inr (inr a)) p = cong (fst f) (cong (x U.·_) (U.·IdR x))
          ∙ sym (p fzero flast a) ∙ pres1 (snd f)

  abstract
    factors : (x : fst A) → isInKer realize x → isInKer project x
    factors x h = T.rec (ST.squash₂ _ _) (λ { (z , p) → cong (fst project)
      (sym (retEq e x) ∙ cong (invEq e)
        (sym p ∙ sym (homPresℤ· K.switch K.attaching z))
        ∙ retEq e (z ℤ[ A ]· K.attaching))
      ∙ homPresℤ· project K.attaching z ∙ cong (z ℤ[ B ]·_) third-collapse-zero
      ∙ rUnitℤ· B z }) (K.span (fst K.switch x) h)

    actual : (x : π' 11 (S₊∙ 4)) → fst realize (fst K.forget (fst I.bottom x))
      ≡ fst StemSeven.JamesBound.Four.suspension x
    actual x = cong (fst Top.Real.realize) (sym (K.triangle (fst I.bottom x)) ∙ K.on-bottom x)
      ∙ Top.Real.realize-bottom x

  module Arg = Argument realize project factors

abstract
  onto : isSurjective realize
  onto y = T.map (λ { (u , p) → invEq e u ,
    cong (fst Top.Real.realize) (secEq e u) ∙ p }) (Top.Real.onto (0 , refl) y)

  square : isInjective D.double → R.TwoCosets → (x : fst A) →
    pos 2 ℤ[ B ]· fst project x ≡ 1π' 11
  square mono bound x = T.rec (ST.squash₂ _ _) (λ { (v , q) →
    sym (homPresℤ· project x (pos 2))
    ∙ Arg.transfer (pos 2 ℤ[ A ]· x) (fst K.forget (fst I.bottom v))
      (homPresℤ· realize x (pos 2) ∙ sym (isInjective→isMono D.double mono q)
        ∙ sym (actual v))
    ∙ J.Q.Im-fib→A⊂Ker-A→B 10 _ T.∣ fst I.bottom v , refl ∣₁ })
    (R.C.kernel _ (Double.square R.residual bound (fst realize x)))
