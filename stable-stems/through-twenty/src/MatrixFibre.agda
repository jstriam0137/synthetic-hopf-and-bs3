{-# OPTIONS --safe --cubical --guardedness #-}
module MatrixFibre where

-- A common class over a composite d followed by h gives a matrix
-- symbol on d with zero image under h. Simple connectivity of the
-- middle space lets us point the track without changing its values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPathP; isConnectedPath)
open import Cubical.Homotopy.Group.LES using (module π'LES)
import TodaFibreReflection as R
import TodaMatrix

module Along {A B E : Pointed₀} (d : B →∙ A) (h : A →∙ E) where
  module F = π'LES (h ∘∙ d)

  module Side {C : Pointed₀} (f : C →∙ B) (p : d ∘∙ f ≡ const∙ C A) where
    target : (h ∘∙ d) ∘∙ f ≡ const∙ C E
    target = ∘∙-assoc h d f ∙ cong (h ∘∙_) p ∙ snd (post∘∙ C h)
    upper = R.Along.inclusion (h ∘∙ d) f target

    abstract
      track : (y : typ C) → snd (fst upper y) ≡ cong (fst h) (λ i → fst (p i) y) ∙ snd h
      track y = cong-∙ ev (∘∙-assoc h d f) (cong (h ∘∙_) p ∙ snd (post∘∙ C h))
        ∙ sym (lUnit _) ∙ cong-∙ ev (cong (h ∘∙_) p) (snd (post∘∙ C h))
        where
        ev : (C →∙ E) → typ E
        ev m = fst m y

  module At {C D X : Pointed₀} (f : C →∙ B) (g : D →∙ B)
      (b : X →∙ C) (c : X →∙ D) where
    module M = TodaMatrix.Pair d f g b c
    Goal = Σ[ z ∈ M.Classes ] M.Member z × (S.map (h ∘∙_) z ≡ ∣ const∙ _ _ ∣₂)

    module Filled (p : M.Left) (q : M.Right) where
      module P = Side f p
      module Q = Side g q
      Agreement = P.upper ∘∙ b ≡ Q.upper ∘∙ c

      private
        module Via (s : Agreement) where
          mid : fst (f ∘∙ b) ≡ fst (g ∘∙ c)
          mid i x = fst (fst (s i) x)

          abstract
            square : (x : typ X) → cong (fst h) (λ i → fst (p i) (fst b x)) ∙ snd h ≡
              cong (fst (h ∘∙ d)) (λ i → mid i x)
                ∙ cong (fst h) (λ i → fst (q i) (fst c x)) ∙ snd h
            square x = sym (P.track (fst b x)) ∙ align (λ i → fst (s i) x)
              ∙ cong (cong (fst (h ∘∙ d)) (λ i → mid i x) ∙_) (Q.track (fst c x))
              where
              align : {u v : typ F.fib} (t : u ≡ v) → snd u ≡ cong (fst (h ∘∙ d)) (cong fst t) ∙ snd v
              align {u} = J (λ v t → snd u ≡ cong (fst (h ∘∙ d)) (cong fst t) ∙ snd v) (lUnit _)

          Coherence = PathP (λ i → mid i (pt X) ≡ pt B) (snd (f ∘∙ b)) (snd (g ∘∙ c))

          module AtPoint (u : Coherence) where
            t : M.Match
            t = ΣPathP (mid , u)

            private
              cancel : {a b c z : typ E} (p : a ≡ c) (q : a ≡ b) (r : b ≡ c) (s : c ≡ z) →
                p ∙ s ≡ q ∙ r ∙ s → sym p ∙ q ∙ r ≡ refl
              cancel p q r s eq = cong (sym p ∙_) (sym align) ∙ lCancel p
                where
                align : p ≡ q ∙ r
                align = sym (compPathr-cancel (sym s) p) ∙ cong (_∙ sym s) (eq ∙ assoc q r s) ∙ compPathr-cancel (sym s) (q ∙ r)

              zero : (x : typ X) → cong (fst h) (M.loop p q t x) ≡ refl
              zero x = cong-∙ (fst h) (sym P₀) (Q₀ ∙ R₀)
                ∙ cong (sym (cong (fst h) P₀) ∙_) (cong-∙ (fst h) Q₀ R₀)
                ∙ cancel (cong (fst h) P₀) (cong (fst h) Q₀) (cong (fst h) R₀) (snd h) (square x)
                where
                P₀ : fst d (fst f (fst b x)) ≡ pt A
                P₀ i = fst (p i) (fst b x)
                Q₀ = cong (fst d) (λ i → mid i x)
                R₀ : fst d (fst g (fst c x)) ≡ pt A
                R₀ i = fst (q i) (fst c x)

              constant : (v : Susp (typ X)) → fst h (fst (M.representative p q t) v) ≡ fst h (pt A)
              constant north = refl
              constant south = refl
              constant (merid x i) k = zero x k i

            goal : Goal
            goal = M.value p q t , M.from-choices p q t , cong ∣_∣₂
              (constantPointed≡ (h ∘∙ M.representative p q t) (funExt λ x → constant x ∙ snd h))

      abstract
        value : isConnected 3 (typ B) → ∣ P.upper ∘∙ b ∣₂ ≡ ∣ Q.upper ∘∙ c ∣₂ → T.∥ Goal ∥₁
        value con eq = T.rec T.squash₁ (λ s → Tr.rec T.squash₁
          (λ u → T.∣ Via.AtPoint.goal s u ∣₁)
          (fst (isConnectedPathP 1 {A = λ i → Via.mid s i (pt X) ≡ pt B}
            (isConnectedPath 2 con _ _) (snd (f ∘∙ b)) (snd (g ∘∙ c)))))
          (Iso.fun S.PathIdTrunc₀Iso eq)
