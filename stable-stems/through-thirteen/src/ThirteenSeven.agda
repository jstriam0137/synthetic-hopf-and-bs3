{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenSeven where

-- Stabilization on S⁷ already reaches the entire thirteenth stem.
-- Its kernel is the cyclic image of the lower octonionic coordinate
-- of W₈ν₁₅², given by δν₁₄² up to sign.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import ThreeByThree using (send; Period)
import StemSeven.TorsionTransfer as Transfer
open import StableStems.Range using (module Stem)
open import LowProducts using (ν²)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import BS3OctonionicProjection using (projection)
open import SuspensionComposition using (iterate; module Post)
open import ThirteenJames using (A₈; A₉; E₈; Stable)
import OctonionicSquare as O
import OctonionicSplitting as Oct
import StemSeven.Signs as Signs
import NineKernel as K
import ZetaTail
open IsGroupHom
open S using (∣_∣₂)

import Cubical.Algebra.Group.Properties
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (≡-×)
open import ThirteenRelation using (read; detect; F; post; column; along; identifies; u)
open import ThirteenKernel using (rise; onto)
open import ThirteenPresentation using (dies)
import ThirteenSplitting as Split

A₇ = π'Gr 19 (S₊∙ 7)
E₇ = suspMapπ'Hom {A = S₊∙ 7} 19
double = compGroupHom E₇ E₈
stabilize : GroupHom A₇ Stable
stabilize = compGroupHom double rise

module J = K.James.Degree 6 19
lower : GroupHom A₈ A₇
lower = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Oct.splitting 19)))
  (snd , makeIsGroupHom (λ _ _ → refl))

boundary : GroupHom F A₇
boundary = compGroupHom J.attaching lower

private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd A₈)
  module X = GroupStr (snd A₉)
  module C = GroupStr (snd Stable)
  module V = GroupStr (snd F)
  e = fst (Oct.splitting 19)
  h = compGroupHom E₈ rise
  module Z = ZetaTail.Column (compGroupHom post h) 1 (sixth-stem 7)

  opaque
    top : isInKer (compGroupHom post h) Z.X.generator
    top = cong (fst rise) (cong (fst column) (sym ThirteenRelation.value ∙ cong (fst detect) (sym identifies)
      ∙ ThirteenRelation.section u) ∙ identifies) ∙ dies

    tail : (x : fst A₇) → fst e (V.1g , x) ≡ fst E₇ x
    tail x = Oct.formula 19 V.1g x ∙ cong (B._· fst E₇ x) (pres1 (snd post)) ∙ B.·IdL _

    bottom : (x : fst A₇) → fst lower (fst E₇ x) ≡ x
    bottom x = cong snd (cong (invEq e) (sym (tail x)) ∙ retEq e (V.1g , x))

    separate : (x : fst A₇) → isInKer stabilize x → isInKer double x
    separate x p = sym (retEq (fst Split.coordinates) (fst double x)) ∙ cong (invEq (fst Split.coordinates))
      (≡-× (cong (invEq (fst (sixth-stem 7))) t ∙ pres1 (snd (invGroupEquiv (sixth-stem 7)))) p
        ∙ sym (pres1 (snd Split.coordinates))) ∙ retEq (fst Split.coordinates) X.1g
      where
      t : isInKer detect (fst double x)
      t = along (fst E₇ x) ∙ cong fst (cong (invEq e) (sym (tail x)) ∙ retEq e (V.1g , x))


opaque
  project : (x : fst A₈) → fst stabilize (fst lower x) ≡ fst h x
  project x = sym (cong (fst h) (sym (secEq e x) ∙ Oct.formula 19 (fst read x) (fst lower x))
    ∙ pres· (snd h) _ _ ∙ cong (C._· fst stabilize (fst lower x)) (Z.zero top (fst read x))
    ∙ C.·IdL _)

  surjective : isSurjective stabilize
  surjective y = T.map (λ { (x , p) → fst lower x , project x ∙ p }) (onto y)

  exact : (x : fst A₇) → isInKer stabilize x ≡ isInIm boundary x
  exact x = hPropExt (C.is-set _ _) T.squash₁
    (λ p → T.map (λ { (a , t) → a , cong (fst lower) t ∙ bottom x })
      (J.preimage (1 , refl) (0 , refl) (fst E₇ x) (separate x p)))
    (T.rec (C.is-set _ _) λ { (a , t) → cong (fst stabilize) (sym t)
      ∙ project (fst J.attaching a) ∙ cong (fst rise) (J.killed a) ∙ pres1 (snd rise) })

private
  module Q = O.On 19 (Stem.suspend 6 ν² 6)
  module R = Signs.At A₇

opaque
  signed : R.Signed Q.bottom (fst boundary Z.X.generator)
  signed = subst2 R.Signed (cong A.inv (cong snd (retEq e (pos 2 ℤ[ F ]· Q.top , A.inv Q.bottom))) ∙
      Cubical.Algebra.Group.Properties.GroupTheory.invInv A₇ Q.bottom)
    (cong (fst boundary) (sym (sixth-stem-at-one 7))) (R.opposite (R.map lower Q.coordinates))

opaque
  two : (x : fst A₇) → isInKer stabilize x → Period 2 A₇ x
  two x p = T.rec (A.is-set _ _) (λ { (v , t) →
    cong (pos 2 ℤ[ A₇ ]·_) (sym t) ∙ send {n = 2} boundary v (Z.X.period v) })
    (transport (exact x) p)

  two-eight : (x : fst A₈) → isInKer h x → Period 2 A₈ x
  two-eight x p = cong (pos 2 ℤ[ A₈ ]·_) (sym (secEq e x))
    ∙ send {n = 2} (GroupEquiv→GroupHom (Oct.splitting 19)) (invEq e x)
      (≡-× (Z.X.period (fst read x)) (two (fst lower x) (project x ∙ p)))

module Odd (r : ℕ) where
  private
    module U = Transfer.At (π'-comm 18 {A = S₊∙ 7}) (π'-comm 26 {A = S₊∙ 15})
      stabilize (suc (2 · r))
    module K₇ = U.Kernel 2 (Transfer.two r) two

  seven : GroupEquiv U.X.group U.Y.group
  seven = K₇.Cover.equivalence 2 (Transfer.two r) (λ y → surjective (pos 2 ℤ[ Stable ]· y))
