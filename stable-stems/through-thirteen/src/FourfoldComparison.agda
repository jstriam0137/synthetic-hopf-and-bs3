{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourfoldComparison where

-- All variation is outer variation if the first two nulls are
-- connected, the third can be changed by a loop of k, and f kills
-- the differences of inner fillers. We move k in the total space
-- only while transporting the competing system back to the first.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import HigherStems.TodaNullVariation as V
import FourfoldToda
import FourfoldInnerVariation
import SuspendedFibre

parallel : {A B : Pointed₀} → isContr S.∥ Susp∙ (typ A) →∙ B ∥₂ →
  {x : A →∙ B} (p q : x ≡ const∙ _ _) → T.∥ p ≡ q ∥₁
parallel {A} {B} trivial p q = T.map (λ z →
  rUnit p ∙ cong (p ∙_) (sym z) ∙ assoc p (sym p) q
    ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q))
  (L.null-loop (sym p ∙ q) (isContr→isProp trivial _ _))
  where module L = V.Adjunct A B

module For {U A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B)
  (k : Susp∙ (typ U) →∙ A) where
  W = Susp∙ (typ U)
  module K = FourfoldToda.Bracket f g h k
  module M = SuspendedFibre.Post U h
  module I = FourfoldInnerVariation.For f g h k
  open K using (module Outer; module Inner; Classes; System; value)
  Left = Outer.LeftNull
  Middle = Outer.RightNull
  Right = M.Total (const∙ W B)

  private
    Over : Left → Middle → Right → Classes → Type₀
    Over p q (l , r) y =
      Σ[ st ∈ FourfoldToda.Bracket.Fillers f g h l p q r ]
        FourfoldToda.Bracket.value f g h l (p , q , r , st) ≡ y

  Vary : System → Classes → Type₀
  Vary (p , q , r , s , t) y =
    T.∥ Σ[ s′ ∈ (Outer.representative p q ≡ const∙ _ _) ] value (p , q , r , s′ , t) ≡ y ∥₁

  module Exact
    (left : isContr S.∥ Susp∙ (typ B) →∙ D ∥₂)
    (middle : isContr S.∥ Susp∙ (typ A) →∙ C ∥₂)
    (onto : M.Onto)
    (zero : (u : Susp∙ (typ (Susp∙ (typ W))) →∙ C) → S.∣ f ∘∙ u ∣₂ ≡ S.∣ const∙ _ _ ∣₂)
    where
    abstract
      reduces : (c d : System) → Vary c (value d)
      reduces (p , q , r , s , t) d@(p′ , q′ , r′ , s′ , t′) =
        T.rec3 T.squash₁ (λ a b e → read (transport (λ i → Over (a i) (b i) (e i) (value d))
            ((s′ , t′) , refl)))
          (parallel left p′ p) (parallel middle q′ q) (M.joined onto k r′ r)
        where
        read : Over p q (k , r) (value d) → Vary (p , q , r , s , t) (value d)
        read ((u , v) , z) = T.∣ u , I.At.independent p q r u t v zero ∙ z ∣₁

      complete : (c : System) (y : Classes) → K.Member y → Vary c y
      complete c y = T.rec T.squash₁ λ { (d , t) → subst (Vary c) t (reduces c d) }
