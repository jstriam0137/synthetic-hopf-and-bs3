{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthCone where

-- The two choices of μ have the same image on the cone of η₁₇.
-- Consequently its restriction kernel and the quotient of the ninth
-- spectrum group by multiplication by η admit actual C₂ coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivEq; invEq; retEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; invGroupEquiv; GroupEquiv≡)
open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import MuClassification using (C₂; Candidate; exists)
open import MuReadout using (W)
open import NineClassification using (moore)
open import NineSpectrumCone using (Factors; test; bottom; at-nine; at-cone; vanishes)
open import NineDecomposables using (Y; generator; stabilized)
import NineDecomposables as D
open IsGroupHom

K = kerGroup bottom

private
  module L = GroupStr (snd W)
  module B = GroupStr (snd C₂)
  module A = GroupStr (snd Y)
  o i : fst C₂
  o = 0 , tt
  i = 1 , tt

  Marked = Σ[ e ∈ GroupEquiv C₂ K ] fst (fst (fst e) i) ≡ generator

  abstract
    unique : isProp Marked
    unique (e , p) (f , q) = Σ≡Prop (λ _ → L.is-set _ _)
      (GroupEquiv≡ (equivEq (funExt (ℤ/2-elim
        {A = λ k → fst (fst e) k ≡ fst (fst f) k}
        (pres1 (snd e) ∙ sym (pres1 (snd f))) (kerGroup≡ bottom (p ∙ sym q))))))

  temporary : Candidate → Marked
  temporary c = D.On.chart c , D.On.generator c
      ∙ cong (fst test) (moore c) ∙ sym (D.computes c)

  point : Marked
  point = T.rec unique temporary exists

cone-kernel : GroupEquiv C₂ K
cone-kernel = fst point

marked : fst (fst (fst cone-kernel) i) ≡ generator
marked = snd point

private
  lift-to-kernel : GroupHom Y K
  fst lift-to-kernel x = fst test x , im∈ker (at-cone (fst test x)) T.∣ x , refl ∣₁
  snd lift-to-kernel = makeIsGroupHom (λ x y → kerGroup≡ bottom (pres· (snd test) x y))

  e = fst cone-kernel
  inverse = GroupEquiv→GroupHom (invGroupEquiv cone-kernel)

third : GroupHom Y C₂
third = compGroupHom lift-to-kernel inverse

abstract
  reads : (x : fst Y) → fst test x ≡ fst (fst e (fst third x))
  reads x = sym (cong fst (secEq e (fst lift-to-kernel x)))

  on-Moore : (c : Candidate) → fst third (stabilized c) ≡ i
  on-Moore c = cong (invEq e)
    (kerGroup≡ bottom (sym (D.computes c) ∙ sym marked)) ∙ retEq e i

  agrees : (c : Candidate) (x : fst Y) → fst third x ≡ fst (D.On.third c) x
  agrees c x = cong (invEq e) (kerGroup≡ bottom (D.On.reads c x
    ∙ cong (λ z → fst (fst (fst (fst z)) (fst (D.On.third c) x))) (unique (temporary c) point)))
      ∙ retEq e (fst (D.On.third c) x)

  unique-factor : (x : fst Y) → isProp (Factors x)
  unique-factor x (u , p) (v , q) = Σ≡Prop (λ _ → A.is-set _ _) (D.injective {u} {v} (p ∙ sym q))

  zero : (x : fst Y) → Factors x → isInKer third x
  zero x p = cong (fst inverse) (kerGroup≡ bottom (vanishes x p)) ∙ pres1 (snd inverse)

  factor : (x : fst Y) → isInKer third x → Factors x
  factor x p = T.rec (unique-factor x) (λ q → q)
    (ker∈im (at-nine x) (reads x ∙ cong (λ k → fst (fst e k)) p ∙ cong fst (pres1 (snd cone-kernel))))

  exact : (x : fst Y) → Factors x ≡ isInKer third x
  exact x = hPropExt (unique-factor x) (B.is-set _ _) (zero x) (factor x)

  onto : isSurjective third
  onto = ℤ/2-elim {A = λ k → isInIm third k}
    T.∣ A.1g , pres1 (snd third) ∣₁
    (T.map (λ c → stabilized c , on-Moore c) exists)
