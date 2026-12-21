{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourfoldDegree where

-- For a final degree map the outer-filler orbit is exactly translation
-- by multiples of that degree. The other four choices are unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; ordinary-degree-class)
import FourfoldOuterVariation as V

module For {B C D : Pointed₀} (n d : ℕ)
  (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) where
  module A = V.For f g h (degree n d)
  open A.K using (module Outer; module Inner; Member)
  G = π'Gr (suc (suc n)) D
  open GroupStr (snd G) using (_·_)

  add : fst G → fst G → fst G
  add u x = (pos d ℤ[ G ]· u) · x

  private
    abstract
      formula : (x : fst G) (u : A.Left) → A.shift x u ≡ add ∣ u ∣₂ x
      formula x u = ST.elim {B = λ x → A.shift x u ≡ add ∣ u ∣₂ x} (λ _ → ST.isSetPathImplicit) (λ a →
        cong (_· ∣ a ∣₂)
          (cong (fst (π'∘∙Hom (suc (suc n)) u))
            (cong (ST.map (λ (v : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc n))) → suspFun∙ (fst v))) (ordinary-degree-class n d))
           ∙ ordinary-source-degree (suc n) d u)) x

  module At (p : Outer.LeftNull) (q : Outer.RightNull) (r : Inner.RightNull)
    (t : Inner.representative q r ≡ const∙ _ _) where
    open A.At p q r t using (Fill; value; realize)
    abstract
      difference : (s s′ : Fill) →
        value s′ ≡ add ∣ A.L.map (sym s′ ∙ s) ∣₂ (value s)
      difference s s′ = cong ∣_∣₂ (A.At.difference p q r t s s′) ∙ formula (value s) _

      orbit : (s : Fill) (y : fst G) →
        T.∥ Σ[ s′ ∈ Fill ] value s′ ≡ y ∥₁ ≡
        T.∥ Σ[ u ∈ fst G ] add u (value s) ≡ y ∥₁
      orbit s y = hPropExt T.squash₁ T.squash₁
        (T.map λ { (s′ , e) → ∣ A.L.map (sym s′ ∙ s) ∣₂ , sym (difference s s′) ∙ e })
        (T.rec T.squash₁ λ { (u , e) → ST.elim
          {B = λ v → add v (value s) ≡ y → T.∥ Σ[ s′ ∈ Fill ] value s′ ≡ y ∥₁}
          (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) (λ a b →
            let (s′ , w) = realize s a
            in T.∣ s′ , cong ∣_∣₂ w ∙ formula (value s) a ∙ b ∣₁) u e })

  abstract
    closed : {x : fst G} → Member x → (u : fst G) → Member (add u x)
    closed {x} m = ST.elim (λ _ → isProp→isSet T.squash₁) (λ a →
      subst Member (formula x a) (A.closed m a))
