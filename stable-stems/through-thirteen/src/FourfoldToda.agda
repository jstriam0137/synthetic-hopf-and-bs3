{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourfoldToda where

-- A fourfold bracket defined by the Toda shuffle. Both triangles
-- use the SAME nullhomotopy q of gh. Their fillers give two paths
-- from ⟨f,g,h⟩ Σk to the constant map. Their difference, in that
-- order, fixes the sign convention for our map out of Σ²W.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; Susp; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import HigherStems.TodaShuffle as Shuffle
open import HigherStems.TodaNullVariation using (module Adjunct)
open ST using (∣_∣₂)

module Bracket {W A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A) where
  open Shuffle.For f g h k public using (module Outer; module Inner)
  private
    module L = Adjunct (Susp∙ (typ W)) D

  Fillers : Outer.LeftNull → Outer.RightNull → Inner.RightNull → Type₀
  Fillers p q r = (Outer.representative p q ≡ const∙ _ _)
                × (Inner.representative q r ≡ const∙ _ _)

  System : Type₀
  System = Σ[ p ∈ Outer.LeftNull ] Σ[ q ∈ Outer.RightNull ]
           Σ[ r ∈ Inner.RightNull ] Fillers p q r

  private
    Paths : System → Type₀
    Paths (p , q , _) = Outer.representative p q ∘∙ suspFun∙ (fst k) ≡ const∙ _ _

    first second : (c : System) → Paths c
    first (p , q , r , s , t) = cong (_∘∙ suspFun∙ (fst k)) s ∙ ΣPathP (refl , sym (rUnit refl))
    second (p , q , r , s , t) = Shuffle.For.vanishing f g h k p q r t

  Coherent : System → Type₀
  Coherent c = first c ≡ second c

  representative : System → Susp∙ (Susp (typ W)) →∙ D
  representative c = L.map (sym (first c) ∙ second c)

  Classes = ST.∥ Susp∙ (Susp (typ W)) →∙ D ∥₂
  value : System → Classes
  value c = ∣ representative c ∣₂
  Member : Classes → Type₀
  Member x = T.∥ Σ[ c ∈ System ] value c ≡ x ∥₁
  Candidate = Σ[ x ∈ Classes ] Member x

  from-system : System → Candidate
  from-system c = value c , T.∣ c , refl ∣₁

  abstract
    coherent-zero : (c : System) → Coherent c → value c ≡ ∣ const∙ _ _ ∣₂
    coherent-zero c e = cong ∣_∣₂
      (cong L.map (cong (sym (first c) ∙_) (sym e) ∙ lCancel (first c)) ∙ L.unit)

    zero-coherent : (c : System) → value c ≡ ∣ const∙ _ _ ∣₂ → T.∥ Coherent c ∥₁
    zero-coherent c zero = T.map (λ e →
      rUnit a ∙ cong (a ∙_) (sym e) ∙ assoc a (sym a) b
      ∙ cong (_∙ b) (rCancel a) ∙ sym (lUnit b))
      (L.null-loop (sym a ∙ b) zero)
      where
      a b : Paths c
      a = first c
      b = second c

    -- Mere nullity of both triples suffices if all their values vanish.
    compatible : ∣ f ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      ∣ g ∘∙ h ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ h ∘∙ k ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      ((c : Outer.Choices) → Outer.value c ≡ ∣ const∙ _ _ ∣₂) →
      ((c : Inner.Choices) → Inner.value c ≡ ∣ const∙ _ _ ∣₂) →
      T.∥ System ∥₁
    compatible a b d left right = T.rec3 T.squash₁ (λ p q r →
      T.map2 (λ s t → p , q , r , s , t)
        (Iso.fun ST.PathIdTrunc₀Iso (left (p , q)))
        (Iso.fun ST.PathIdTrunc₀Iso (right (q , r))))
      (Iso.fun ST.PathIdTrunc₀Iso a) (Iso.fun ST.PathIdTrunc₀Iso b)
      (Iso.fun ST.PathIdTrunc₀Iso d)

  Independent = (c d : System) → value c ≡ value d

  candidate-is-prop : Independent → isProp Candidate
  candidate-is-prop independent (x , px) (y , py) =
    ΣPathP (T.rec2 (ST.squash₂ x y)
      (λ { (c , p) (d , q) → sym p ∙ independent c d ∙ q }) px py ,
      isProp→PathP (λ _ → T.squash₁) _ _)

  canonical : Independent → T.∥ System ∥₁ → Candidate
  canonical i = T.rec (candidate-is-prop i) from-system
