{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesSpanStep where

-- A retraction onto each successive cofiber suffices. In particular,
-- compatibility with basepoints is unnecessary, since smashing with
-- the two-sphere may be replaced by two ordinary suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.SmashProduct using (_⋀_)
open import Cubical.HITs.Susp using (Susp; suspFun; suspFunComp; suspFunIdFun)
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import JamesLowDimension using (module Stage)
open import JamesTopSmash using (Quot; cell; wall)
open import SmashTwoSuspensions using (module For)
open import StemSeven.FromThree using (S)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.JamesRestriction using (Factor)
open import StemSeven.JamesSpan using (span)
open import StemSeven.ProjectiveExtension using (L; obs)
open import StemSeven.ProjectiveFour using (Result)
open import StemSeven.SpanFive using (Span)

Retract : Type₀ → Type₀ → Type₀
Retract A B = Σ[ f ∈ (A → B) ] Σ[ g ∈ (B → A) ] ((x : A) → g (f x) ≡ x)

CofibStep : ℕ → Type₀
CofibStep n = Retract (typ (Quot (suc n))) (S₊∙ 2 ⋀ Quot n)

private
  join : {A B C : Type₀} → Retract A B → Retract B C → Retract A C
  join (f , g , p) (h , k , q) = h ∘ f , g ∘ k , λ x → cong g (q (f x)) ∙ p x

  suspend : {A B : Type₀} → Retract A B → Retract (Susp A) (Susp B)
  suspend (f , g , p) = suspFun f , suspFun g , funExt⁻
    (sym (suspFunComp g f) ∙ cong suspFun (funExt p) ∙ suspFunIdFun)

  point : Stage.𝕁 0
  point = invEq Stage.𝕁₀≃Unit tt
  contract : (z : Stage.𝕁 0) → point ≡ z
  contract = retEq Stage.𝕁₀≃Unit

  base : typ (Quot 0) → Stage.𝕁 1
  base (P.inl tt) = I.incl point
  base (P.inr z) = z
  base (P.push z i) = I.incl (contract z i)

  face : (z : Stage.𝕁 0) (p : point ≡ z) →
    Square (wall 0 point) refl (wall 0 z) (cong (cell 0 ∘ I.incl) p)
  face _ = J (λ z p → Square (wall 0 point) refl (wall 0 z) (cong (cell 0 ∘ I.incl) p))
    (λ i j → wall 0 point (i ∨ j))

  recover : (z : typ (Quot 0)) → cell 0 (base z) ≡ z
  recover (P.inl tt) = sym (wall 0 point)
  recover (P.inr z) = refl
  recover (P.push z i) j = face z (contract z) i (~ j)

  extend : (n : ℕ) (f : Stage.𝕁 (suc n) → L)
    → ((z : Stage.𝕁 n) → f (I.incl z) ≡ refl) → typ (Quot n) → L
  extend n f p (P.inl tt) = refl
  extend n f p (P.inr z) = f z
  extend n f p (P.push z i) = p z (~ i)

  twice : ℕ → ℕ
  twice 0 = 0
  twice (suc n) = suc (suc (twice n))

  size : ℕ → ℕ
  size n = suc (suc (twice n))

abstract
  start : Retract (typ (Quot 0)) (S₊ 2)
  start = join (base , cell 0 , recover)
    (fst Stage.𝕁₁≃X , invEq Stage.𝕁₁≃X , retEq Stage.𝕁₁≃X)

  next : (n : ℕ) → CofibStep n → Retract (typ (Quot n)) (S₊ (size n)) →
    Retract (typ (Quot (suc n))) (S₊ (size (suc n)))
  next n step r = join step (join (Iso.fun two , Iso.inv two , Iso.ret two)
    (suspend (suspend r)))
    where
    two : Iso (S₊∙ 2 ⋀ Quot n) (Susp (Susp (typ (Quot n))))
    two = For.two (Quot n)

  chart : ((n : ℕ) → CofibStep n) → (n : ℕ) → Retract (typ (Quot n)) (S₊ (size n))
  chart step 0 = start
  chart step (suc n) = next n (step n) (chart step n)

  factor : ((n : ℕ) → CofibStep n) → (n : ℕ) →
    Factor (I.incl {X∙ = S₊∙ 2} {n = n}) (size n)
  factor step n f p with chart step n
  ... | (a , b , h) = T.∣ a ∘ cell n , extend n f p ∘ b ,
    (λ z → cong (extend n f p) (sym (h (cell n z)))) ∣₁

  finish : EtaOnto → ((n : ℕ) → CofibStep n) → (v : Result) → Span S (obs 4 (fst v))
  finish eta step = span eta (factor step 1) (factor step 2) (factor step 3)
