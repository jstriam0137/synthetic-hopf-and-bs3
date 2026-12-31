{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySevenEight where

-- The extra octonionic factor is the ternary thirteenth stem.
-- Suspension is injective and captures every binary class on S⁸.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import BinaryDescent using (module Step)
open import BinaryBounds using (Upper)
open import BoundedSuspension using (Bounded)
open import OddSphereFiniteness using (module Odd)
open import BS3OctonionicProjection using (projection)
open import TwentySeventhTransfer public using (A₇; c₇)
import OctonionicSplitting as Oct
import BinaryProductBound
import ThirteenComplete
open IsGroupHom

A₈ = π'Gr 27 (S₊∙ 8)
c₈ = π'-comm 26 {A = S₊∙ 8}
E₇ = suspMapπ'Hom {A = S₊∙ 7} 26
module P = BinaryProductBound.At c₈ c₇ (Oct.splitting 26) using (finite)

abstract
  power : (n : ℕ) → Inverse 3 (2 ^ n)
  power zero = inverse 3 1 1 0 refl
  power (suc n) = compose (inverse 3 2 2 1 refl) (power n)

  cancel : {G : Group₀} (r : ℕ) (x : fst G) → Period 3 G x → Period (2 ^ r) G x →
    x ≡ GroupStr.1g (snd G)
  cancel {G} r x p q = sym (snd (power r) G x p) ∙ cong (pos (fst (power r)) ℤ[ G ]·_) q
    ∙ rUnitℤ· G _

private
  U = π'Gr 27 (S₊∙ 15)
  e = fst (Oct.splitting 26)
  module B = GroupStr (snd A₈)
  module D = Chart 2 U (ThirteenComplete.stable 0) using (period)
  post = π'∘∙Hom 27 projection
  project : GroupHom A₈ U
  project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Oct.splitting 26)))
    (fst , makeIsGroupHom (λ _ _ → refl))

  abstract
    right : (y : fst A₇) → fst e (1π' 28 , y) ≡ fst E₇ y
    right y = Oct.formula 26 (1π' 28) y ∙ cong (B._· fst E₇ y) (pres1 (snd post)) ∙ B.·IdL _

abstract
  finite : Bounded A₈
  finite = T.map (λ { (n , t) → n + 2 · suc n , P.finite 2 n D.period t }) (Odd.bounded 2 19)

  mono : isInjective E₇
  mono y t = cong snd (sym (retEq e (1π' 28 , y)) ∙ cong (invEq e)
    (right y ∙ t ∙ sym (pres1 (snd (Oct.splitting 26)))) ∙ retEq e (1π' 28 , 1π' 27))

  hit : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInIm E₇ x
  hit r x t = let a , b = invEq e x in T.∣ b ,
    sym (right b) ∙ cong (λ u → fst e (u , b))
      (sym (cancel {U} r a (D.period a) (send {n = 2 ^ r} project x t))) ∙ secEq e x ∣₁

  seven : Upper {A₈} 8 c₈ → Upper {A₇} 8 c₇
  seven = Step.via-mono c₇ c₈ E₇ mono 8
