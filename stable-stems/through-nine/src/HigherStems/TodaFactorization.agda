{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.TodaFactorization where

-- Factoring the right-hand entry of an actual Toda construction.
-- The compatibility of its right nullhomotopies is explicit; it is not
-- inferred from mere vanishing of the adjacent composites.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural

module For {W V A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A)
  (u : V →∙ B) (v : W →∙ V) where

  module Source = Toda.Bracket f g h
  module Companion = Toda.Bracket f g u
  module Along = Natural.Pre f g h k
  module Through = Natural.Pre f g u v
  module Target = Through.Target

  Factor : Type₀
  Factor = h ∘∙ k ≡ u ∘∙ v

  right-null : Factor → Source.RightNull → Target.RightNull
  right-null factor q = Natural.ReplaceRight.right-null f g factor (Along.right-null q)

  Match : Factor → Source.RightNull → Companion.RightNull → Type₀
  Match factor q r = right-null factor q ≡ Through.right-null r

  -- The left nullhomotopy p is shared literally.  The last input is the
  -- exact remaining compatibility needed to compare the two maps.
  representative-factor : (factor : Factor) (p : Source.LeftNull)
    (q : Source.RightNull) (r : Companion.RightNull) → Match factor q r →
    Source.representative p q ∘∙ suspFun∙ (k .fst)
      ≡ Companion.representative p r ∘∙ suspFun∙ (v .fst)
  representative-factor factor p q r match = Along.representative-natural p q
    ∙ Natural.ReplaceRight.representative-natural f g factor p (Along.right-null q)
    ∙ cong (Target.representative p) match
    ∙ sym (Through.representative-natural p r)

  class-factor : (factor : Factor) (p : Source.LeftNull)
    (q : Source.RightNull) (r : Companion.RightNull) → PT.∥ Match factor q r ∥₁ →
    Along.class-map (Source.value (p , q))
      ≡ Through.class-map (Companion.value (p , r))
  class-factor factor p q r = PT.rec (ST.squash₂ _ _)
    (λ match → cong ST.∣_∣₂ (representative-factor factor p q r match))

  -- Vanishing of a homotopy group may provide mere equality of nulls;
  -- it need not make their full, untruncated type a proposition.
  RightAgreement : Type₀
  RightAgreement = (q r : Target.RightNull) → PT.∥ q ≡ r ∥₁

  Factored : Source.Classes → Type₀
  Factored x = PT.∥ Σ[ c ∈ Companion.Candidate ]
    Along.class-map x ≡ Through.class-map (fst c) ∥₁

  -- Every elimination here has the proposition Factored x as its target.
  -- No factorization path or companion nullhomotopy is selected globally.
  member : RightAgreement → ST.∣ h ∘∙ k ∣₂ ≡ ST.∣ u ∘∙ v ∣₂ →
    PT.∥ Companion.RightNull ∥₁ → (x : Source.Classes) → Source.Member x → Factored x
  member agree factor null x m = PT.rec3 PT.squash₁
    (λ { e r ((p , q) , path) → PT.∣ Companion.from-choices (p , r) ,
      cong Along.class-map (sym path)
        ∙ class-factor e p q r (agree (right-null e q) (Through.right-null r)) ∣₁ })
    (Iso.fun ST.PathIdTrunc₀Iso factor) null m

  candidate : RightAgreement → ST.∣ h ∘∙ k ∣₂ ≡ ST.∣ u ∘∙ v ∣₂ →
    PT.∥ Companion.RightNull ∥₁ → (c : Source.Candidate) → Factored (fst c)
  candidate agree factor null (x , m) = member agree factor null x m
