{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PrimitiveTen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure

private
  module TenAlternatives where
    -- Classify arbitrary (unpointed) operations in this bidegree.
    -- A representative can be chosen from 0, x⁵ and −x⁵ after reduction.
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
    open import Cubical.Foundations.Path using (compPathl-cancel)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import StemSeven.EulerSection using (K; B; section; Section)
    open import StemSeven.CircleFifth using (c)
    open import StemSeven.CircleUnit using (top; top-unit)
    open import StemSeven.FifthClass using (power; by; reveal)
    open import StemSeven.FifthDerivative using (five)
    open import StemSeven.LoopCoefficient using (triple)
    open import StemSeven.PowerCoefficients using (T₁₀; T₁₁; module D₁₀)
    open import StemSeven.ProjectiveTenLift using (integral)
    open import StemSeven.FifthPrimitive using (pow)
    import StemSeven.ReductionValues as R

    Form : (K → typ T₁₀) → Type₀
    Form f = ((x : K) → f x ≡ refl) ⊎ (((x : K) → f x ≡ pow x) ⊎ ((x : K) → f x ≡ sym (pow x)))

    private
      abstract
        as-power : (a : coHom 2 B) → a ⌣ (a ⌣ (a ⌣ (a ⌣ a))) ≡ power a
        as-power a = sym (cong (fst (by 8 a)) (cong (fst (by 6 a))
          (cong (fst (by 4 a)) (reveal 2 a a) ∙ reveal 4 a (a ⌣ a))
          ∙ reveal 6 a (a ⌣ (a ⌣ a))) ∙ reveal 8 a (a ⌣ (a ⌣ (a ⌣ a))))

      module Pull (V : Pointed₀) (u : B → K) (r : Section u) (f : K → pt V ≡ pt V)
        (d : B → pt V ≡ pt V) (p : K → pt V ≡ pt V) (e : (b : B) → d b ≡ f (u b)) where
        along : (x : K) → f x ≡ d (fst r x)
        along x = cong f (sym (snd r x)) ∙ sym (e (fst r x))

        abstract
          cases : ((b : B) → d b ≡ refl) ⊎ (((b : B) → d b ≡ p (u b)) ⊎ ((b : B) → d b ≡ sym (p (u b))))
            → ((x : K) → f x ≡ refl) ⊎ (((x : K) → f x ≡ p x) ⊎ ((x : K) → f x ≡ sym (p x)))
          cases (inl z) = inl λ x → along x ∙ z (fst r x)
          cases (inr (inl h)) = inr (inl λ x → along x ∙ h (fst r x) ∙ cong p (snd r x))
          cases (inr (inr h)) = inr (inr λ x → along x ∙ h (fst r x) ∙ cong sym (cong p (snd r x)))

      red : coHomK 10 → typ T₁₀
      red = fst D₁₀.op
      module On (u : B → K) (p : ST.∣ u ∣₂ ≡ c) (r : Section u)
        (f : K → typ T₁₀) (g : B → coHomK 10) (e : (b : B) → red (g b) ≡ f (u b)) where
        module A = R.At B 10 T₁₁ red D₁₀.add D₁₀.three (snd D₁₀.op) top g (λ b → five (u b))
        abstract
          choose : T.∥ Form f ∥₁
          choose = T.map (Pull.cases T₁₁ u r f (λ b → red (g b)) pow e)
            (A.classify (cong (fst (fst top)) (as-power ST.∣ u ∣₂ ∙ cong power p) ∙ top-unit))

    abstract
      classify : (f : K → typ T₁₀) → T.∥ Form f ∥₁
      classify f = ST.elim {B = λ a → a ≡ c → T.∥ Form f ∥₁}
        (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
        (λ u p → T.rec2 T.squash₁ (λ r g → On.choose u p r f (fst g) (snd g))
          (section u p) (integral (λ b → f (u b)))) c refl

-- No nontrivial additive operation K(ℤ,2) → K(ℤ/3,10).
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Data.Empty using (rec)
open import StemSeven.PowerCoefficients using (T₁₀; T₁₁)
open import StemSeven.FifthPrimitive using (pow; impossible)
open TenAlternatives using (classify)

private
  module In (V : Pointed₀) where
    K = coHomK 2
    A = pt V ≡ pt V
    Add : (K → A) → Type₀
    Add f = (x y : K) → f (x +ₖ y) ≡ f x ∙ f y
    abstract
      vanish : (p : K → A) → (Add p → Cubical.Data.Empty.⊥) → (f : K → A) → Add f →
        ((x : K) → f x ≡ refl) ⊎ (((x : K) → f x ≡ p x) ⊎ ((x : K) → f x ≡ sym (p x)))
        → (x : K) → f x ≡ refl
      vanish p no f add (inl z) = z
      vanish p no f add (inr (inl h)) = rec (no (subst Add (funExt h) add))
      vanish p no f add (inr (inr h)) = rec (no (subst Add
        (funExt λ x → cong sym (h x)) neg))
        where
        neg : Add (λ x → sym (f x))
        neg x y = cong sym (cong f (commₖ 2 x y) ∙ add y x) ∙ symDistr (f y) (f x)

abstract
  vanish : (f : coHomK 2 → typ T₁₀) → ((x y : coHomK 2) → f (x +ₖ y) ≡ f x ∙ f y) →
    T.∥ ((x : coHomK 2) → f x ≡ refl) ∥₁
  vanish f add = T.map (In.vanish T₁₁ pow impossible f add) (classify f)
