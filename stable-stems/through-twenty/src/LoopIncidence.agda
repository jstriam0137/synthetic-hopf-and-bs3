{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopIncidence where

-- A cohomology class on a fibre restricts on the loop-space inclusion
-- by desuspension of its transgression. No connectivity assumption is
-- needed once a class and its incidence equation are supplied.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.FiberCofiberEvaluation using (module Evaluation)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module Along {X L U : Pointed₀} (q : X →∙ L) (v : Susp∙ (typ U) →∙ L) where
  module E = Evaluation q
  module D = LES.Sequence E.fiber-inclusion ℤ/2
  module H (n : ℕ) = Exact.Functor ℤ/2 (suc n)
  module S (n : ℕ) = LES.Suspension ℤ/2 n

  private
    adj = ΩSuspAdjointIso {A = U} {B = L}
    f : U →∙ Ω L
    f = Iso.inv adj v

  j : U →∙ fiber∙ q
  fst j x = pt X , sym (fst f x ∙ sym (snd q))
  snd j = cong {B = λ _ → typ (fiber∙ q)} (λ z → pt X , sym (z ∙ sym (snd q))) (snd f)
    ∙ cong {B = λ _ → typ (fiber∙ q)} (λ z → pt X , sym z) (sym (lUnit (sym (snd q))))

  private
    cone : Susp∙ (typ U) →∙ E.layer
    fst cone north = inl _
    fst cone south = inr (pt X)
    fst cone (merid u i) = push (fst j u) i
    snd cone = refl

    over : (z : typ (Susp∙ (typ U))) → fst (E.evaluation ∘∙ cone) z ≡ fst (Iso.fun adj f) z
    over north = refl
    over south = snd q
    over (merid u i) k = compPath-filler (fst f u) (sym (snd q)) (~ k) i

    pin : (z : typ (Susp∙ (typ U))) →
      fst (connecting∙ (fst E.fiber-inclusion) ∘∙ cone) z ≡ fst (suspFun∙ (fst j)) z
    pin north = refl
    pin south = refl
    pin (merid u i) = refl

  abstract
    reads : (n : ℕ) (b : coHomRed n ℤ/2 (fiber∙ q)) (db : coHomRed (suc n) ℤ/2 L) →
      coHomFun∙ (suc n) E.evaluation db ≡ fst (D.connecting n) b →
      fst (S.up n {A = U}) (coHomFun∙ n j b) ≡ coHomFun∙ (suc n) v db
    reads n b db eq = sym (S.up-natural n j b)
      ∙ sym (H.homotopy n _ _ pin (fst (S.up n) b))
      ∙ sym (H.compose n cone _ (fst (S.up n) b))
      ∙ cong (coHomFun∙ (suc n) cone) (sym eq)
      ∙ H.compose n cone E.evaluation db
      ∙ H.homotopy n _ _ over db
      ∙ cong (λ z → coHomFun∙ (suc n) z db) (Iso.sec adj v)
