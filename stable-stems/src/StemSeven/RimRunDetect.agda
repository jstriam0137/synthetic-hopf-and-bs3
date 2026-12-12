{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunDetect where

-- A lift of η₄ through J₂(S²) provides a class in π₆S³ whose
-- product with η² has James–Hopf invariant η₅η₆η₇.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; toSuspPointed; north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso; bot□)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Morphisms
open import SuspendedEtaChain using (η₄; η₅)
open import StemSeven.JamesEta using (η₆; η₇)
open import StemSeven.JamesEtaLift using (eta-lift)
open import StemSeven.RimRunJames using (extension)
open import StemSeven.RimRunQuaternion using (pre)
open import StemSeven.JamesCorrection using (precompose)
import StemSeven.EtaPre as P
import JamesRimPrimaryLift as J

NonzeroCube : Type₀
NonzeroCube = ¬ ST.∣ η₅ ∘∙ (η₆ ∘∙ η₇) ∣₂ ≡ 1π' 8

Killed : Type₀
Killed = (x : π' 6 (S₊∙ 3)) → pre (precompose x) ≡ 1π' 8

private
  module Adj (X : Pointed₀) where
    S = Susp∙ (typ X)
    L = Ω S
    A = ST.setTruncIso (botᵣIso {A = X} 5)
    B = ST.setTruncIso (botᵣIso {A = X} 7)
    pre₁ : π' 6 S → π' 8 S
    pre₁ x = ST.map (_∘∙ η₇) (ST.map (_∘∙ η₆) x)
    pre₂ : π' 5 L → π' 7 L
    pre₂ x = ST.map (_∘∙ η₆) (ST.map (_∘∙ η₅) x)

    step : (n : ℕ) (β : S₊∙ (suc (suc n)) →∙ S₊∙ (suc n))
      (f : S₊∙ (suc n) →∙ L) →
      Iso.fun (botᵣIso {A = X} (suc n)) f ∘∙ suspMap (suc n) β ≡
      Iso.fun (botᵣIso {A = X} (suc (suc n))) (f ∘∙ β)
    step n β f = cong (Iso.fun (botᵣIso {A = X} (suc n)) f ∘∙_) (sym (P.With.to-normal β))
      ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
        , sym (rUnit refl))

    abstract
      transpose : (x : π' 5 L) → pre₁ (Iso.fun A x) ≡ Iso.fun B (pre₂ x)
      transpose = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (cong (_∘∙ η₇) (step 4 η₅ f) ∙ step 5 η₆ (f ∘∙ η₅))

      zero : Iso.fun B (1π' 7) ≡ 1π' 8
      zero = cong ST.∣_∣₂ (ΣPathP
        (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl))

  module A = Adj (S₊∙ 2)
  module B = Adj (S₊∙ 4)

  read = π'∘∙Hom 4 J.read-word
  low = π'∘∙Hom 4 J.collapse
  σ = toSuspPointed (S₊∙ 4)
  post = π'∘∙Hom 4 σ
  cube = ST.∣ η₅ ∘∙ (η₆ ∘∙ η₇) ∣₂

  abstract
    first : Killed → (u : π' 5 A.L) → A.pre₂ u ≡ 1π' 7
    first kill u = sym (Iso.ret A.B (A.pre₂ u)) ∙ cong (Iso.inv A.B)
      (sym (A.transpose u) ∙ kill (Iso.fun A.A u) ∙ sym A.zero) ∙ Iso.ret A.B _

    commute : (h : A.L →∙ B.L) (u : π' 5 A.L) →
      B.pre₂ (fst (π'∘∙Hom 4 h) u) ≡ fst (π'∘∙Hom 6 h) (A.pre₂ u)
    commute h = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (cong (_∘∙ η₆) (∘∙-assoc h f η₅) ∙ ∘∙-assoc h (f ∘∙ η₅) η₆)

    project : (h : A.L →∙ B.L) → h ∘∙ J.read-word ≡ σ ∘∙ J.collapse →
      (u : π' 5 J.stage) → fst (π'∘∙Hom 4 h) (fst read u) ≡ fst post (fst low u)
    project h eq = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (sym (∘∙-assoc h J.read-word f) ∙ cong (_∘∙ f) eq ∙ ∘∙-assoc σ J.collapse f)

    value : cube ≡ Iso.fun B.B (B.pre₂ (fst post ST.∣ η₄ ∣₂))
    value = cong ST.∣_∣₂ (sym (∘∙-assoc η₅ η₆ η₇))
      ∙ cong B.pre₁ (cong ST.∣_∣₂ (bot□ 4 η₄))
      ∙ B.transpose (fst post ST.∣ η₄ ∣₂)

abstract
  killed→zero : Killed → cube ≡ 1π' 8
  killed→zero kill = T.rec (ST.squash₂ _ _) (λ { (h , eq) →
    T.rec (ST.squash₂ _ _) (λ { (u , p) → value ∙ cong (Iso.fun B.B)
      (cong B.pre₂ (cong (fst post) (sym p) ∙ sym (project h eq u)) ∙ commute h (fst read u)
        ∙ cong (fst (π'∘∙Hom 6 h)) (first kill (fst read u))
        ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 6 h))) ∙ B.zero }) eta-lift }) extension
