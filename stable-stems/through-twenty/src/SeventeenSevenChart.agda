{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSevenChart where

-- The two axes exchanged when crossing S⁸ are σ′μη and σμη.
-- The resulting equivalence agrees with E² on ker H₇.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)

private module CyclicComplement where
  -- Compare the second summand of a splitting with a binary quotient.
  -- The cyclic first summand may have an odd part. Multiplication by
  -- that odd factor replaces it by the surviving binary coordinate.
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; ·-identityˡ)
  open import Cubical.Data.Sigma using (≡-×; _×_)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; inverse)
  import ComplementExchange
  open IsGroupHom

  Bit = ℤGroup/ 2

  module At {U X W Y : Group₀} (c : Comm Y) (e : GroupEquiv (DirProd U X) W)
    (E : GroupHom X W) (D : GroupHom W Y) where
    private
      module A = GroupStr (snd X)
      module B = GroupStr (snd U)
      module C = GroupStr (snd W)
      module P = GroupStr (snd Y)
    H : GroupHom W U
    H = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) (fst , makeIsGroupHom (λ _ _ → refl))
    ED = compGroupHom E D

    private
      module Odd (k : ℕ) where
        m = suc (2 · k)
        abstract
          odd : (G : Group₀) (x : fst G) → Period 2 G x → pos m ℤ[ G ]· x ≡ x
          odd G x p = sym (GroupStr.·IdR (snd G) _)
            ∙ snd (inverse 2 m 1 k (·-identityˡ m ∙ cong suc (·-comm 2 k))) G x p

    module With (inc : (x : fst X) → fst (fst e) (B.1g , x) ≡ fst E x)
      (onto : isSurjective D) (two : Killed 2 Y)
      (k : ℕ)
      (even : (w : fst W) → isInKer D w → Period (Odd.m k) U (fst H w))
      (χ : GroupHom Bit U) (injection : isInjective χ)
      (covers : (u : fst U) → isInIm χ (pos (Odd.m k) ℤ[ U ]· u))
      (f : GroupHom X Bit)
      (cancel : (x : fst X) → isInKer f x → isInKer ED x → x ≡ A.1g)
      (v : fst X) (mark : fst f v ≡ fone) (dies : isInKer ED v) where
      private
        open Odd k
        left : GroupHom (DirProd U X) U
        left = fst , makeIsGroupHom (λ _ _ → refl)
        right : GroupHom (DirProd U X) X
        right = snd , makeIsGroupHom (λ _ _ → refl)
        incU : GroupHom U (DirProd U X)
        incU = (λ u → u , A.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (A.·IdL _)))
        q = compGroupHom (GroupEquiv→GroupHom e) D
      s = compGroupHom χ (compGroupHom incU q)
      module K = ComplementExchange.At c s ED f using (module With; joint)

      private
        abstract
          value : (z : fst Bit) (x : fst X) → fst K.joint (z , x) ≡ fst q (fst χ z , x)
          value z x = cong (fst s z P.·_) (cong (fst D) (sym (inc x)))
            ∙ sym (pres· (snd q) (fst χ z , A.1g) (B.1g , x))
            ∙ cong (fst q) (≡-× (B.·IdR _) (A.·IdL _))

          independent : (z : fst Bit) (x : fst X) → isInKer K.joint (z , x) → z ≡ fzero
          independent z x t = injection z
            (sym (odd U (fst χ z) (send {n = 2} χ z (ℤ/2-elim {A = Period 2 Bit} refl refl z)))
              ∙ cong (pos m ℤ[ U ]·_)
                  (sym (cong fst (retEq (fst e) (fst χ z , x))))
                ∙ even _ (sym (value z x) ∙ t))

          cover : isSurjective K.joint
          cover y = T.rec T.squash₁ (λ { (w , t) → from w (invEq (fst e) w) (secEq (fst e) w) t }) (onto y)
            where
            from : (w : fst W) (a : fst (DirProd U X)) → fst (fst e) a ≡ w → fst D w ≡ y → isInIm K.joint y
            from w (u , x) p t = T.map (λ { (z , a) →
              let b = pos m ℤ[ X ]· x in
              (z , b) , value z b ∙ cong (fst q) (≡-× a refl)
                ∙ cong (fst q) (sym (≡-× (homPresℤ· left (u , x) (pos m))
                  (homPresℤ· right (u , x) (pos m))))
                ∙ homPresℤ· q (u , x) (pos m)
                ∙ cong (pos m ℤ[ Y ]·_) (cong (fst D) p ∙ t)
                ∙ odd Y y (two y) }) (covers u)

          section : (z : fst Bit) → T.∥ Σ[ x ∈ fst X ] (fst f x ≡ z) × isInKer ED x ∥₁
          section = ℤ/2-elim {A = λ z → T.∥ Σ[ x ∈ fst X ] (fst f x ≡ z) × isInKer ED x ∥₁}
            T.∣ A.1g , pres1 (snd f) , pres1 (snd ED) ∣₁ T.∣ v , mark , dies ∣₁

      open K.With cover independent cancel section public

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; _⊕_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SeventeenEighthPassage using (A₇; A₈; A₉; E₇; E₈; E²)
open import SeventeenSevenAxis using (H₇; v; killed)
open import SeventeenEightKernel using (U; e; inclusion; even)
open import SeventeenSevenKernel using (V; module M)
open import BinaryFlagChart using (Bit; Plane; Triple; Four)
open import GeneratedFrames using (Generated)
import SeventeenSevenKernel

import PeriodCharts as P
import ProjectedBinarySplit
import TenthComplete as Ten
open IsGroupHom

private
  e₁₀ = Ten.stable 3
  point : fst U
  point = fst (fst e₁₀) (3 , tt)
  module Head = ProjectedBinarySplit.At (π'-comm 23 {A = S₊∙ 15}) idGroupHom e₁₀
    point (send {n = 2} (GroupEquiv→GroupHom e₁₀) (3 , tt) refl) refl using (cover; mark; monic; out)
  module Exchange = CyclicComplement.At (π'-comm 24 {A = S₊∙ 9}) e E₇ E₈ using (module With)

  abstract
    covers : (x : fst U) → isInIm Head.out (pos 3 ℤ[ U ]· x)
    covers x = Head.cover (pos 3 ℤ[ U ]· x)
      (sym (multiply U x 2 3) ∙ Chart.period 5 U e₁₀ x)

    binary : Killed 2 Four
    binary = P.both {Bit} {Triple} 2 (P.period 1 1)
      (P.both {Bit} {Plane} 2 (P.period 1 1) (P.both {Bit} {Bit} 2 (P.period 1 1) (P.period 1 1)))

module Given (gen : Generated V) (odd : M.Odd) (onto : isSurjective E₈)
  (nine : GroupEquiv Four A₉) where
  two : Killed 2 A₉
  two = P.along 2 nine binary

  module K = SeventeenSevenKernel.Given gen odd two
  open K public using (coordinate; mark)
  private
    module Comparison = Exchange.With inclusion onto two 1 even Head.out Head.monic covers
      coordinate K.cancel v mark killed using (chart; over; s; under)

  comparison : GroupEquiv A₇ A₉
  comparison = Comparison.chart

  twenty-four-seven : GroupEquiv Four A₇
  twenty-four-seven = compGroupEquiv nine (invGroupEquiv comparison)

  twenty-five-eight : GroupEquiv (C 6 ⊕ Four) A₈
  twenty-five-eight = compGroupEquiv (GroupEquivDirProd e₁₀ twenty-four-seven) e

  abstract
    exponent : Killed 2 A₇
    exponent = P.along 2 twenty-four-seven binary

    suspension : (x : fst A₇) → isInKer H₇ x → fst (fst comparison) x ≡ fst E² x
    suspension x t = Comparison.over x (K.Bit.zero x t)

    puncture : fst (fst comparison) v ≡ fst E₈ (fst (fst e) (point , 1π' 24))
    puncture = Comparison.under v killed
      ∙ cong (fst Comparison.s) mark
      ∙ cong (λ z → fst E₈ (fst (fst e) (z , 1π' 24))) Head.mark
