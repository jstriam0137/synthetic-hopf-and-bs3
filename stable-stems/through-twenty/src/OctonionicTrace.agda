{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OctonionicTrace where

-- The octonionic coordinate of a desuspension is unambiguous
-- after any exponent-two readout. A Whitehead indeterminacy
-- contributes twice its argument, up to sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import BS3OctonionicProjection using (projection)
open import ThreeByThree using (Period)
import HopfKernel.Brunerie
import OctonionicSplitting as Oct
import OctonionicSquare as O
import StemSeven.Signs as Signs
import JamesDifferential
open IsGroupHom

module At (m : ℕ) where
  private module W = HopfKernel.Brunerie.Critical 6 using (w)
  U = π'Gr (suc m) (S₊∙ 15)
  A₈ = π'Gr (suc m) (S₊∙ 8)
  E₇ = suspMapπ'Hom {A = S₊∙ 7} m
  E₈ = suspMapπ'Hom {A = S₊∙ 8} (suc m)
  P = π'∘∙Hom (suc m) W.w
  put = π'∘∙Hom (suc m) projection
  put₉ = compGroupHom put E₈
  step = suspMapπ'Hom {A = S₊∙ 14} m
  e = Oct.splitting m
  trace : GroupHom A₈ U
  trace = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
    (fst , makeIsGroupHom λ _ _ → refl)

  private module G = GroupStr (snd A₈)
  abstract
    head : (x : fst U) → fst trace (fst put x) ≡ x
    head x = cong (fst trace) (sym (Oct.formula m x (1π' (suc m))
      ∙ cong (fst put x G.·_) (pres1 (snd E₇)) ∙ G.·IdR _))
      ∙ cong fst (retEq (fst e) _)

  module Test {V : Group₀} (f : GroupHom U V)
      (bit : (x : fst U) → Period 2 V (fst f x)) where
    read = compGroupHom trace f
    private
      module B = GroupStr (snd V)
      module D = Signs.At V using (map; reverse; zero)
      abstract
        suspended : (x : fst (π'Gr m (S₊∙ 14))) → isInKer read (fst P (fst step x))
        suspended = S.elim (λ _ → isProp→isSet (B.is-set _ _)) λ g →
          let module C = O.On m g
          in D.zero (D.reverse (D.map read C.coordinates))
            (cong (fst f) (cong fst (retEq (fst e) _))
              ∙ homPresℤ· f C.top (pos 2) ∙ bit C.top)

    module Along (desuspend : isSurjective step)
        (kernel : (x : fst A₈) → isInKer E₈ x → isInIm P x) where
      abstract
        invisible : (x : fst A₈) → isInKer E₈ x → isInKer read x
        invisible x t = T.rec (B.is-set _ _) (λ { (v , p) →
          T.rec (B.is-set _ _) (λ { (u , q) →
            cong (fst read) (sym (cong (fst P) q ∙ p)) ∙ suspended u })
            (desuspend v) }) (kernel x t)

      module Onto (onto : isSurjective E₈) where
        module R = JamesDifferential.Along.Onto E₈ read invisible onto
        open R public using (hom; triangle)
        abstract
          section : (x : fst U) → fst hom (fst put₉ x) ≡ fst f x
          section x = triangle (fst put x) ∙ cong (fst f) (head x)
