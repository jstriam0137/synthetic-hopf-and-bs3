{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourfoldInnerVariation where

-- Postcomposition by f measures the possible change of inner filler.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; invSusp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import HigherStems.TodaNullVariation as V
import HigherStems.TodaShuffle as Shuffle
import FourfoldToda

private
  cancel : {X : Type₀} {x y : X} (p q : x ≡ y) → sym p ∙ q ≡ refl → p ≡ q
  cancel p q e = rUnit p ∙ cong (p ∙_) (sym e)
    ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  unloop : {X : Type₀} {x y : X} (p : x ≡ y) (a : x ≡ x) →
    sym p ∙ a ∙ p ≡ refl → a ≡ refl
  unloop {x = x} p a = J (λ y p → sym p ∙ a ∙ p ≡ refl → a ≡ refl)
    (λ e → rUnit a ∙ lUnit (a ∙ refl) ∙ e) p

module For {W A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where
  module K = FourfoldToda.Bracket f g h k
  open K using (module Outer; module Inner; System; Classes)
  module L = V.Adjunct (Susp∙ (typ W)) C
  private
    module M = V.Adjunct (Susp∙ (typ W)) D
    module J = Shuffle.For f g h k
  module At (p : Outer.LeftNull) (q : Outer.RightNull) (r : Inner.RightNull)
    (s : Outer.representative p q ≡ const∙ _ _) where
    Fill = Inner.representative q r ≡ const∙ _ _
    system : Fill → System
    system t = p , q , r , s , t
    value : Fill → Classes
    value t = K.value (system t)

    private
      last = J.vanishing p q r
      first = Outer.representative p q ∘∙ suspFun∙ (fst k)
      -- Hold the shuffle comparison a fixed. The rest of the free
      -- nullhomotopy depends on t only through postcomposition by f.
      step : fst first ≡ (λ x → fst f (fst (Inner.representative q r) (invSusp x))) →
        Fill → first ≡ const∙ _ _
      step a t = constantPointed≡ first (a ∙
        cong (λ z x → fst f (z (invSusp x))) (cong fst t) ∙ funExt (λ _ → snd f))

      vary : (a : fst first ≡ (λ x → fst f (fst (Inner.representative q r) (invSusp x)))) →
        (t t′ : Fill) → cong (f ∘∙_) t ≡ cong (f ∘∙_) t′ → step a t ≡ step a t′
      vary a t t′ e = cong (constantPointed≡ first) (cong (a ∙_)
        (cong (_∙ funExt (λ _ → snd f)) (cong (λ z i x → fst (z i) (invSusp x)) e)))

      eq : (t t′ : Fill) → cong (f ∘∙_) t ≡ cong (f ∘∙_) t′ → last t ≡ last t′
      eq t t′ e = vary _ t t′ e

    abstract
      -- The adjunct of the difference loop measures the change in t.
      difference : (t t′ : Fill) →
        ST.∣ f ∘∙ L.map (sym t ∙ t′) ∣₂ ≡ ST.∣ const∙ _ _ ∣₂ → value t ≡ value t′
      difference t t′ zero = T.rec (ST.squash₂ _ _) (λ w →
        cong (λ z → ST.∣ M.map (sym (cong (_∘∙ suspFun∙ (fst k)) s ∙ ΣPathP (refl , sym (rUnit refl))) ∙ z) ∣₂)
          (eq t t′ (cancel _ _ (sym (cong-∙ (f ∘∙_) (sym t) t′)
           ∙ unloop (snd (post∘∙ _ f)) _ w))))
        (M.null-loop (V.Post.loop _ f (sym t ∙ t′))
          (sym (cong ST.∣_∣₂ (V.Post.natural _ f (sym t ∙ t′))) ∙ zero))

      independent : (t t′ : Fill) →
        ((u : Susp∙ (typ (Susp∙ (typ W))) →∙ C) → ST.∣ f ∘∙ u ∣₂ ≡ ST.∣ const∙ _ _ ∣₂) →
        value t ≡ value t′
      independent t t′ zero = difference t t′ (zero _)
