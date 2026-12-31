{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSuspendedCorrection where

-- A multiple of the right axis has a lift one dimension higher.
-- Compose that lift with the suspension of a class on S⁹. Its
-- realization on the five-sphere desuspends after doubling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; botᵣ)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
open IsGroupHom
open ST using (∣_∣₂)

private module U = M.InDegree 10
H = π'Gr 11 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 4} 10
F₀ = π'Gr 9 M.Q.fib

module Degree (n : ℕ) where
  G = π'Gr (4 + n) (S₊∙ 5)
  E₄ = suspMapπ'Hom {A = S₊∙ 4} (3 + n)
  module V = M.InDegree (3 + n)
  F = π'Gr (2 + n) M.Q.fib
  J₂ = π'Gr (3 + n) M.stage
  shift = suspMapπ'Hom {A = S₊∙ 9} (1 + n)

  module By (δ : GroupHom J₂ F) (δ₀ : GroupHom (π'Gr 10 M.stage) F₀)
    (natural : (a : S₊∙ (2 + n) →∙ S₊∙ 9) (x : π' 11 M.stage) →
      fst δ (fst (Pre.With.At.by (suspMap (1 + n) a) M.stage) x)
      ≡ fst (Pre.With.At.by a M.Q.fib) (fst δ₀ x))
    (two : (x : fst H) → isInIm E (pos 2 ℤ[ H ]· x))
    (lift-24 : (v : fst F₀) → isInIm δ₀ (pos 24 ℤ[ F₀ ]· v)) where

    Adjust : fst F → Type₀
    Adjust y = T.∥ Σ[ x ∈ fst J₂ ] (fst δ x ≡ y) × isInIm E₄ (pos 2 ℤ[ G ]· fst V.realize x) ∥₁

    module At (a : S₊∙ (2 + n) →∙ S₊∙ 9) where
      b = suspMap (1 + n) a
      c = suspMap (2 + n) b
      low = Pre.With.At.by b (S₊∙ 4)
      high = Pre.With.At.by c (S₊∙ 5)
      middle = Pre.With.At.by b M.stage
      right = Pre.With.At.by a M.Q.fib
      abstract
        realizes : (x : π' 11 M.stage) →
          fst V.realize (fst middle x) ≡ fst high (fst U.realize x)
        realizes = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)
            ∙ cong (botᵣ {A = M.X} 11 (M.read ∘∙ f) ∘∙_) (Pre.With.to-normal c))

        square : (x : π' 11 (S₊∙ 4)) → fst E₄ (fst low x) ≡ fst high (fst E x)
        square = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (suspend-composite-at 10 (3 + n) u c)

        image : (x : π' 11 M.stage) → isInIm E₄ (pos 2 ℤ[ G ]· fst V.realize (fst middle x))
        image x = T.map (λ { (y , t) → fst low y , square y ∙ cong (fst high) t
          ∙ homPresℤ· high (fst U.realize x) (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) (sym (realizes x)) })
          (two (fst U.realize x))

        hit : (v : S₊∙ 10 →∙ M.Q.fib) → Adjust (pos 24 ℤ[ F ]· ∣ v ∘∙ b ∣₂)
        hit v = T.map (λ { (x , t) → fst middle x ,
          (natural a x ∙ cong (fst right) t ∙ homPresℤ· right ∣ v ∣₂ (pos 24)) , image x })
          (lift-24 ∣ v ∣₂)

    abstract
      correct : isSurjective shift → (v : S₊∙ 10 →∙ M.Q.fib) (z : π' (3 + n) (S₊∙ 10)) →
        Adjust (pos 24 ℤ[ F ]· fst (π'∘∙Hom (2 + n) v) z)
      correct onto v z = T.rec T.squash₁ (λ { (u , t) →
        subst (λ y → Adjust (pos 24 ℤ[ F ]· fst (π'∘∙Hom (2 + n) v) y)) t (test u) }) (onto z)
        where
        test : (u : π' (2 + n) (S₊∙ 9)) → Adjust (pos 24 ℤ[ F ]· fst (π'∘∙Hom (2 + n) v) (fst shift u))
        test = ST.elim (λ _ → isProp→isSet T.squash₁) λ a → At.hit a v
