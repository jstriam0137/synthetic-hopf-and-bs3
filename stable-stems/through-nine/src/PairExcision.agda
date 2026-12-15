{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairExcision where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.PairCollapse using (inc; pair; module Under)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM; Null; contract; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.NineRunLift as Lift7
open import StemSeven.NineRunExcision using (compose)
open import SuspendedClasses using (pointed)
import MiddlePair

-- The two suspensions put the inclusion X₆ → X₈ just inside the
-- range of homotopy excision. Thus the exponent of the quotient
-- bounds the image of any readout trivial on the middle skeleton.
Σ² : Type₀ → Pointed₀
Σ² X = Susp∙ (Susp X)

private
  Y = S₊∙ 4
  module Upper {A B : Type₀} (i : A → B) (ca : isConnected 4 A)
    (ci : isConnectedFun 7 i) where
    j : Σ² A →∙ Σ² B
    j = up 2 i , refl
    C = Σ² (P.cofib i)
    private
      module M = BM 5 8 12 (fst j) (c-up 2 4 ca) (cf-up 2 7 i ci) (0 , refl)
      eq : P.cofib (fst j) ≃ typ C
      eq = quotient 2 i (Cubical.Foundations.Equiv.idEquiv _)
      c : isConnected 2 (typ C)
      c = isConnectedSubtr 2 8 (c-up 2 8 (isConnectedCofib 6 ci))

    module At (f : Σ² B →∙ Y) (kill : (v : S₊ 12 → typ (Σ² A)) →
      T.∥ fst f ∘ fst j ∘ v ≡ (λ _ → north) ∥₁)
      (ex : Exponent 8 (π'Gr 11 C)) where
      h = π'∘∙Hom 11 f
      private
        proj : Σ² B →∙ (typ C , fst eq (P.inl tt))
        proj = (fst eq ∘ inc (fst j)) , cong (fst eq) (sym (P.push north))
        q = π'∘∙Hom 11 proj

        abstract
          kernel : (x : π' 12 (Σ² B)) → fst q x ≡ 1π' 12 → fst h x ≡ 1π' 12
          kernel = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
            λ u z → T.rec (ST.squash₂ _ _) (λ { (v , t) →
              T.rec (ST.squash₂ _ _) (λ p →
                pointed (isConnectedSubtr 3 2 (sphereConnected 4))
                  (f ∘∙ u) (const∙ _ Y) (sym (cong (fst f ∘_) t) ∙ p)) (kill v) })
              (M.factor eq (fst u) (T.map (cong fst)
                (Iso.fun (ST.PathIdTrunc₀Iso {a = proj ∘∙ u} {b = const∙ _ _}) z)))

      abstract
        bound : (x : π' 12 (Σ² B)) → pos 8 ℤ[ π'Gr 11 Y ]· fst h x ≡ 1π' 12
        bound x = sym (homPresℤ· h x (pos 8))
          ∙ kernel (pos 8 ℤ[ π'Gr 11 (Σ² B) ]· x) (homPresℤ· q x (pos 8)
            ∙ move-exp 11 8 (Cubical.Foundations.Equiv.idEquiv _) c (pt C) ex _ (fst q x))

  -- Maps trivial on X₄ descend on X₆ to the two-cell quotient.
  module Middle {A B : Type₀} (j : A → B) (f : B → S₊ 4)
    (p : f ∘ j ≡ (λ _ → north)) (vanish : Null 11 (P.cofib j)) where
    descend : P.cofib j → S₊ 4
    descend (P.inl tt) = north
    descend (P.inr b) = f b
    descend (P.push a i) = p (~ i) a

    abstract
      trivial : (y : S₊ 12 → B) → T.∥ f ∘ y ≡ (λ _ → north) ∥₁
      trivial y = T.map (cong (descend ∘_)) (vanish (inc j ∘ y) (P.inl tt))

module On (e : Enhanced) where
  open Enhanced e
  open Lift7.On e using (X₄; X₆; X₈; c₆)
  module D = MiddlePair.On e
  i : X₆ → X₈
  i = inc a₇ ∘ inc a₆

  private
    ci : isConnectedFun 7 i
    ci = isConnectedComp (inc a₇) (inc a₆) 7
      (inrConnected 7 (λ _ → tt) a₇
        (isConnected→isConnectedFun 7 (isConnectedSubtr 7 1 (sphereConnected 7))))
      (inrConnected 7 (λ _ → tt) a₆ (isConnected→isConnectedFun 7 (sphereConnected 6)))

    module U = Upper i c₆ ci

  abstract
    bound : (f : Σ² X₈ →∙ Y) → fst f ∘ up 2 (i ∘ D.j) ≡ (λ _ → north)
      → Exponent 8 (π'Gr 11 (Σ² (P.cofib i)))
      → (x : π' 12 (Σ² X₈)) → pos 8 ℤ[ π'Gr 11 Y ]· fst (π'∘∙Hom 11 f) x ≡ 1π' 12
    bound f p ex = U.At.bound f
      (Middle.trivial (up 2 D.j) (fst f ∘ up 2 i)
        (sym (cong (fst f ∘_) (compose 2 i D.j)) ∙ p) D.vanish) ex
