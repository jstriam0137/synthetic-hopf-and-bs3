{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaRaise where

-- Adjunction for a loop-space target and double suspension when
-- the middle arrow is a degree map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (S; raise; iterate)
open import SuspendedClasses using (normalize)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaSuspension as Suspension

private
  open IsGroupHom

  module At (X : Pointed₀) where
    Y = Susp∙ (typ X)
    ε : Susp∙ (typ (Ω Y)) →∙ Y
    fst ε north = north
    fst ε south = north
    fst ε (merid q i) = q i
    snd ε = refl

    abstract
      evaluate : (n : ℕ) (g : S n →∙ Ω Y) →
        ε ∘∙ suspFun∙ (fst g) ≡ botᵣ {A = X} (suc n) g
      evaluate n g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

      adjoint : (n : ℕ) (x : fst (π'Gr n (Ω Y))) →
        fst (π'∘∙Hom (suc n) ε) (fst (suspMapπ'Hom n) x) ≡ ST.map (botᵣ {A = X} (suc n)) x
      adjoint n = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
        (cong (ε ∘∙_) (sym (normalize n g)) ∙ evaluate n g)

module Loops {m n : ℕ} (X : Pointed₀) (k : ℕ)
  (f : S n →∙ Ω (Susp∙ (typ X))) (h : S m →∙ S n) where
  private
    open At X
    module V = GroupStr (snd (π'Gr (suc (suc m)) Y))
    f' = botᵣ {A = X} (suc n) f
    g' = degree (suc n) k
    h' = suspMap m h
    module B = Suspension.Between f (degree n k) h
    module N = Natural.Post ε (suspFun∙ (fst f)) g' h'
    module L = Variation.SameLeftClass (ε ∘∙ suspFun∙ (fst f)) f' g' h'
    post = π'∘∙Hom (suc (suc m)) ε

  abstract
    send : (x : fst (π'Gr (suc m) (Ω Y))) → Toda.Bracket.Member f (degree n k) h x →
      Toda.Bracket.Member f' g' h' (V.inv (ST.map (botᵣ {A = X} (suc (suc m))) x))
    send x p = subst L.Target.Member
      (presinv (snd post) _ ∙ cong V.inv (adjoint (suc m) x))
      (L.member (cong ST.∣_∣₂ (evaluate n f)) _ (N.member _
        (B.member-at (suspFun∙ (fst f)) g' h' refl (ordinary-degree-class n k)
          (cong ST.∣_∣₂ (normalize m h)) x p)))

module Twice {m n d : ℕ} (k : ℕ) (f : S n →∙ S d) (h : S m →∙ S n) where
  private
    f' = suspMap n f
    g' = degree (suc n) k
    h' = suspMap m h
    module B = Suspension.Between f (degree n k) h
    module C = Suspension.Between f' g' h'
    module Target = Toda.Bracket (raise n d 2 f) (degree (suc (suc n)) k) (raise m n 2 h)
    top = π'Gr (suc (suc (suc m))) (S (suc (suc d)))
    E = suspMapπ'Hom {A = S (suc d)} (suc (suc m))
    module V = GroupStr (snd top)

  abstract
    send : (x : fst (π'Gr (suc m) (S d))) → Toda.Bracket.Member f (degree n k) h x →
      Target.Member (fst (iterate (suc m) d 2) x)
    send x p = subst Target.Member
      (cong V.inv (presinv (snd E) _) ∙ GroupTheory.invInv top _)
      (C.member-at (raise n d 2 f) (degree (suc (suc n)) k) (raise m n 2 h)
        (cong ST.∣_∣₂ (normalize (suc n) f')) (ordinary-degree-class (suc n) k)
        (cong ST.∣_∣₂ (normalize (suc m) h')) _
        (B.member-at f' g' h' (cong ST.∣_∣₂ (normalize n f))
          (ordinary-degree-class n k) (cong ST.∣_∣₂ (normalize m h)) x p))
