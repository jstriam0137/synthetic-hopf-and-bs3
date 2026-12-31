{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdFirstSuspensions where

-- The two sources of the Moore lifts have vanishing suspension
-- after composition with the Hopf map. In both degrees the
-- James invariant on the target is injective.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import ThirdJamesMark using (module L)
open import JamesTest using (James; Agreement)
open import ReflectingJamesReadout using (james; comparison)
import JamesFirstSuspension
import JamesFibreComparison
import TwelfthBottom
import TwelfthThreeAxes as Axes
import TwelfthJamesImage as Read
open IsGroupHom

post : (n : ℕ) → GroupHom (π'Gr n (S₊∙ 3)) (π'Gr (suc n) (S₊∙ 3))
post n = compGroupHom (π'∘∙Hom n HopfMap) (suspMapπ'Hom n)

private
  module At (h : James) (p : Agreement h) where
    module M = L.With h (JamesFibreComparison.On.j h p) (λ _ → refl) 13
    H = L.H h 13
    e = TwelfthBottom.three
    abstract
      mono : isMono H
      mono {x} {y} q = sym (secEq (fst e) x)
        ∙ cong (fst Axes.axes) (Read.mono {invEq (fst e) x} {invEq (fst e) y}
          (sym (Axes.At.reads h p _) ∙ cong (fst H) (secEq (fst e) x)
            ∙ q ∙ cong (fst H) (sym (secEq (fst e) y)) ∙ Axes.At.reads h p _))
        ∙ secEq (fst e) y

      zero : (x : π' 14 (S₊∙ 2)) → isInKer (suspMapπ'Hom {A = S₊∙ 2} 13) x
      zero x = isMono→isInjective H mono _ (M.annihilate x)

abstract
  six : (x : π' 6 (S₊∙ 3)) → isInKer (post 5) x
  six x = JamesFirstSuspension.zero (fst (π'∘∙Hom 5 HopfMap) x)

  fourteen : (x : π' 14 (S₊∙ 3)) → isInKer (post 13) x
  fourteen x = T.rec (ST.squash₂ _ _) (λ p → At.zero james p (fst (π'∘∙Hom 13 HopfMap) x)) comparison
