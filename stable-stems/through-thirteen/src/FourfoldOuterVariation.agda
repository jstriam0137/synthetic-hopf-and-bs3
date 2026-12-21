{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourfoldOuterVariation where

-- With all three nullhomotopies and the inner filler held fixed, the
-- remaining choices give exactly one orbit under precomposition by Σ²k.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; ·Susp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import HigherStems.TodaNullVariation as V
import HigherStems.TodaShuffle as Shuffle
import FourfoldToda
open import TodaTranslation using (module Adjunction)

private
  image : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
    (t : F b ≡ c) (p q : x ≡ b) →
    sym (cong F p ∙ t) ∙ (cong F q ∙ t)
      ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
  image F t p q =
    cong (_∙ (cong F q ∙ t)) (symDistr (cong F p) t)
    ∙ sym (assoc (sym t) (sym (cong F p)) (cong F q ∙ t))
    ∙ cong (sym t ∙_) (assoc (sym (cong F p)) (cong F q) t)
    ∙ cong (λ r → sym t ∙ r ∙ t) (sym (cong-∙ F (sym p) q))

  insert : {X : Type₀} {x y : X} (p q r : x ≡ y) →
    sym q ∙ r ≡ (sym q ∙ p) ∙ (sym p ∙ r)
  insert p q r = sym (sym (assoc (sym q) p (sym p ∙ r))
    ∙ cong (sym q ∙_) (assoc p (sym p) r ∙ cong (_∙ r) (rCancel p) ∙ sym (lUnit r)))

  left : {X : Type₀} {x y : X} (p : x ≡ y) (r : y ≡ y) → sym (p ∙ sym r) ∙ p ≡ r
  left p r = cong (_∙ p) (symDistr p (sym r)) ∙ sym (assoc r (sym p) p)
    ∙ cong (r ∙_) (lCancel p) ∙ sym (rUnit r)

module For {W A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where
  module K = FourfoldToda.Bracket f g h k
  open K using (module Outer; module Inner; System; representative; Classes; Member)
  module L = V.Adjunct (Susp∙ (typ A)) D
  private
    module M = V.Adjunct (Susp∙ (typ W)) D
    open Adjunction (Susp∙ (typ W)) D
    b = suspFun∙ (fst k)
    c = suspFun∙ (fst b)
    end : const∙ (Susp∙ (typ A)) D ∘∙ b ≡ const∙ _ _
    end = ΣPathP (refl , sym (rUnit refl))

  Left = Susp∙ (typ (Susp∙ (typ A))) →∙ D

  translate : (Susp∙ (typ (Susp∙ (typ W))) →∙ D) → Left → Susp∙ (typ (Susp∙ (typ W))) →∙ D
  translate x u = ·Susp (Susp∙ (typ W)) (u ∘∙ c) x

  shift : Classes → Left → Classes
  shift x u = ST.map (λ z → translate z u) x

  module At (p : Outer.LeftNull) (q : Outer.RightNull) (r : Inner.RightNull)
    (t : Inner.representative q r ≡ const∙ _ _) where
    Fill = Outer.representative p q ≡ const∙ _ _
    system : Fill → System
    system s = p , q , r , s , t
    value : Fill → Classes
    value s = K.value (system s)

    private
      pull : Fill → Outer.representative p q ∘∙ b ≡ const∙ _ _
      pull s = cong (_∘∙ b) s ∙ end
      last = Shuffle.For.vanishing f g h k p q r t

    abstract
      difference : (s s′ : Fill) →
        representative (system s′) ≡ translate (representative (system s)) (L.map (sym s′ ∙ s))
      difference s s′ = cong M.map (insert (pull s) (pull s′) last)
        ∙ product _ _ ∙ cong (λ x → ·Susp (Susp∙ (typ W)) x (representative (system s)))
          (cong M.map (image (_∘∙ b) end s′ s) ∙ V.Pre.natural b (sym s′ ∙ s))

      realize : (s : Fill) (u : Left) →
        Σ[ s′ ∈ Fill ] representative (system s′) ≡ translate (representative (system s)) u
      realize s u = s ∙ sym w , difference s (s ∙ sym w)
        ∙ cong (translate (representative (system s))) (cong L.map (left s w) ∙ Iso.sec L.comparison u)
        where
        w : const∙ (Susp∙ (typ A)) D ≡ const∙ _ _
        w = Iso.inv L.comparison u

  abstract
    closed : {x : Classes} → Member x → (u : Left) → Member (shift x u)
    closed m u = T.map (λ { ((p , q , r , s , t) , a) →
      let (s′ , e) = At.realize p q r t s u
      in (p , q , r , s′ , t) , cong ST.∣_∣₂ e ∙ cong (λ z → shift z u) a }) m
