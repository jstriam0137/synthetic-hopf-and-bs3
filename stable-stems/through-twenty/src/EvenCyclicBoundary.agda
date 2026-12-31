{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenCyclicBoundary where

-- A cyclic boundary and its Hopf target have the same even order.
-- If the reading of the boundary spans all doubles, only the
-- involution can escape detection. Killing that involution gives
-- joint injectivity of the quotient map and the Hopf reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; _+_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At {F A B Z : Group₀} (cA : Comm A) (cZ : Comm Z)
  (d : GroupHom F A) (E : GroupHom A B) (H : GroupHom A Z)
  (r m : ℕ) (size : 2 · m ≡ 2 + r)
  (e : GroupEquiv (ℤGroup/ (2 + r)) F) (h : GroupEquiv (ℤGroup/ (2 + r)) Z)
  (w : fst A) (mark : fst d (fst (fst e) fone) ≡ w)
  (killed : (x : fst F) → isInKer E (fst d x))
  (kernel : (x : fst A) → isInKer E x → isInIm d x)
  (twice : T.∥ Σ[ k ∈ ℤ ] k ℤ[ Z ]· fst H w ≡ pos 2 ℤ[ Z ]· fst (fst h) fone ∥₁) where
  module U = Chart (suc r) F e
  module C = Chart (suc r) Z h
  module V = GroupStr (snd A)
  abstract
    powers : (x : fst F) → Σ[ n ∈ ℕ ] pos n ℤ[ A ]· w ≡ fst d x
    powers x = n , cong (pos n ℤ[ A ]·_) (sym mark) ∙ sym (homPresℤ· d U.generator (pos n))
      ∙ cong (fst d) (U.generates x)
      where n : ℕ
            n = fst (invEq (fst e) x)

    detects : (n : ℕ) → isInKer H (pos n ℤ[ A ]· w) →
      Period 2 Z (pos n ℤ[ Z ]· C.generator)
    detects n p = T.rec (GroupStr.is-set (snd Z) _ _) (λ { (k , t) →
      sym (homPresℤ· power C.generator (pos 2)) ∙ cong (fst power) (sym t)
        ∙ homPresℤ· power (fst H w) k
        ∙ cong (k ℤ[ Z ]·_) (sym (homPresℤ· H w (pos n)) ∙ p)
        ∙ rUnitℤ· Z k }) twice
      where power : GroupHom Z Z
            power = Torsion.scale Z cZ n

  private
    u = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv h))
      (GroupEquiv→GroupHom e)

    abstract
      carry : fst u C.generator ≡ U.generator
      carry = cong (fst (fst e))
        (Cubical.Foundations.Equiv.retEq (fst h) fone)

  abstract
    invisible : (x : fst F) → isInKer H (fst d x) → Period 2 F x
    invisible x z = subst (Period 2 F)
      (homPresℤ· u C.generator (pos n) ∙ cong (pos n ℤ[ F ]·_) carry ∙ U.generates x)
      (send {n = 2} u _ (detects n (cong (fst H) (snd (powers x)) ∙ z)))
      where n : ℕ
            n = fst (invEq (fst e) x)

    two : (x : fst F) → isInKer d x → Period 2 F x
    two x p = invisible x (cong (fst H) p ∙ pres1 (snd H))

    residual : (x : fst A) → isInKer E x → isInKer H x →
      T.∥ Σ[ v ∈ fst F ] pos m ℤ[ A ]· fst d v ≡ x ∥₁
    residual x p h = T.map (λ { (y , t) →
      let v , a = U.divide 1 m size y (invisible y (cong (fst H) t ∙ h))
      in v , sym (homPresℤ· d v (pos m)) ∙ cong (fst d) a ∙ t }) (kernel x p)

  module Given (period : Period m A w) where
    abstract
      all : (x : fst A) → isInKer E x → Period m A x
      all x p = T.rec (V.is-set _ _) (λ { (v , t) →
        let n , q = powers v
            f = Torsion.scale A cA n
        in subst (Period m A) (q ∙ t) (send {n = m} f w period) }) (kernel x p)

      joint : (x : fst A) → isInKer E x → isInKer H x → x ≡ V.1g
      joint x p h = T.rec (V.is-set _ _) (λ { (v , t) →
        sym t ∙ all _ (killed v) }) (residual x p h)
