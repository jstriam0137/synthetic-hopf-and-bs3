{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaLoopAdjunction where

-- The adjoint of a Toda bracket in a loop space belongs to the
-- bracket of the adjoint and the two suspended maps, up to sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun∙; toΩ→fromSusp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (S)
open import SuspendedClasses using (normalize)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaSuspension as Suspension

private
  open IsGroupHom

  module At (Y : Pointed₀) where
    ε : Susp∙ (typ (Ω Y)) →∙ Y
    fst ε north = pt Y
    fst ε south = pt Y
    fst ε (merid q i) = q i
    snd ε = refl

    abstract
      evaluate : (n : ℕ) (g : S n →∙ Ω Y) →
        ε ∘∙ suspFun∙ (fst g) ≡ toΩ→fromSusp {A = S n} {B = Y} g
      evaluate n g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

      adjoint : (n : ℕ) (x : fst (π'Gr n (Ω Y))) →
        fst (π'∘∙Hom (suc n) ε) (fst (suspMapπ'Hom n) x) ≡ ST.map (toΩ→fromSusp {A = S n} {B = Y}) x
      adjoint n = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
        (cong (ε ∘∙_) (sym (normalize n g)) ∙ evaluate n g)

module On {a b c : ℕ} (Y : Pointed₀)
  (f : S c →∙ Ω Y) (g : S b →∙ S c) (h : S a →∙ S b)
  (F : S (suc c) →∙ Y)
  (G : S (suc b) →∙ S (suc c)) (H : S (suc a) →∙ S (suc b)) where
  private
    open At Y
    module V = GroupStr (snd (π'Gr (suc (suc a)) Y))
    module B = Suspension.Between f g h
    module N = Natural.Post ε (suspFun∙ (fst f)) G H
    module L = Variation.SameLeftClass (ε ∘∙ suspFun∙ (fst f)) F G H
    post = π'∘∙Hom (suc (suc a)) ε

  abstract
    send : ST.∣ toΩ→fromSusp {A = S c} {B = Y} f ∣₂ ≡ ST.∣ F ∣₂ →
      ST.∣ suspFun∙ (fst g) ∣₂ ≡ ST.∣ G ∣₂ →
      ST.∣ suspFun∙ (fst h) ∣₂ ≡ ST.∣ H ∣₂ →
      (x : fst (π'Gr (suc a) (Ω Y))) → Toda.Bracket.Member f g h x →
      Toda.Bracket.Member F G H (V.inv (ST.map (toΩ→fromSusp {A = S (suc a)} {B = Y}) x))
    send p q r x hx = subst L.Target.Member
      (presinv (snd post) _ ∙ cong V.inv (adjoint (suc a) x))
      (L.member (cong ST.∣_∣₂ (evaluate c f) ∙ p) _ (N.member _
        (B.member-at (suspFun∙ (fst f)) G H refl q r x hx)))
