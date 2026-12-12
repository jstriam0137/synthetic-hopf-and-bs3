{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LoopSphereCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import Cubical.ZCohomology.RingStructure.RingLaws
import JamesThreeLetterProduct as T
import JamesThirdDegreeSix as Detect
import JamesRimPrimaryLift as R

private
  Words = J.James (S₊∙ 2)
  u : S₊ 2 → coHomK 2
  u = Tr.∣_∣ₕ

  letter-square : (x : S₊ 2) → u x ⌣ₖ u x ≡ 0ₖ 4
  letter-square north = refl
  letter-square south = refl
  letter-square (merid a i) j = (cong₂Funct (_⌣ₖ_ {n = 2} {m = 2})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ k → u (merid a k) ⌣ₖ u north))
    ∙ (λ t k → ⌣ₖ-0ₖ 2 2 (u (merid a k)) t)) j i

  even-swap : {X : Type₀} (a b : coHom 2 X) → a ⌣ b ≡ b ⌣ a
  even-swap {X} a b = gradedComm'-⌣ 2 2 a b ∙ even _ ∙ transportRefl _
    where
    even : (b : coHom 4 X) → (-ₕ'^ 2 · 2) b ≡ b
    even = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
      (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t)))

  L : {X : Type₀} → (X → Words) → coHom 2 X
  L f = ST.∣ (λ t → T.linear (f t)) ∣₂
  Q₄ : {X : Type₀} → (X → Words) → coHom 4 X
  Q₄ f = ST.∣ (λ t → T.quadratic (f t)) ∣₂

  SquareLaw : {X : Type₀} → (X → Words) → Type₀
  SquareLaw f = L f ⌣ L f ≡ Q₄ f +ₕ Q₄ f

  cons-square : {X : Type₀} (a : X → S₊ 2) (f : X → Words) →
    SquareLaw f → SquareLaw (λ t → a t J.∷ f t)
  cons-square {X} a f law = rightDistr-⌣ 2 2 A B (A +ₕ B)
    ∙ cong₂ _+ₕ_ (leftDistr-⌣ 2 2 A A B
      ∙ cong (_+ₕ AB) (cong ST.∣_∣₂ (funExt λ t → letter-square (a t)))
      ∙ lUnitₕ 4 AB)
      (leftDistr-⌣ 2 2 B A B ∙ cong₂ _+ₕ_ (even-swap B A) law)
    ∙ assocₕ 4 AB AB (Q₄ f +ₕ Q₄ f)
    ∙ AbGroupTheory.comm-4 (coHomGroup 4 X) AB AB (Q₄ f) (Q₄ f)
    where
    A = ST.∣ (λ t → u (a t)) ∣₂
    B = L f
    AB = A ⌣ B

  empty-square : {X : Type₀} → SquareLaw {X} (λ _ → J.[])
  empty-square = 0ₕ-⌣ 2 2 (0ₕ 2) ∙ sym (lUnitₕ 4 (0ₕ 4))

  square-on-three : SquareLaw T.word₃
  square-on-three = cons-square fst (λ p → fst (snd p) J.∷ (snd (snd p) J.∷ J.[]))
    (cons-square (λ p → fst (snd p)) (λ p → snd (snd p) J.∷ J.[])
      (cons-square (λ p → snd (snd p)) (λ _ → J.[]) empty-square))

  cube : coHomK 2 → coHomK 6
  cube x = x ⌣ₖ (x ⌣ₖ x)

  six : coHomK 6 → coHomK 6
  six z = let t = z +ₖ (z +ₖ z) in t +ₖ t

  CubeLaw : {X : Type₀} → (X → Words) → Type₀
  CubeLaw {X} f = Path (coHom 6 X) ST.∣ (λ t → cube (T.linear (f t))) ∣₂
    ST.∣ (λ t → six (T.cubic (f t))) ∣₂

  cube-on-three : CubeLaw T.word₃
  cube-on-three = cong (L T.word₃ ⌣_) square-on-three
    ∙ leftDistr-⌣ 2 4 (L T.word₃) (Q₄ T.word₃) (Q₄ T.word₃)
    ∙ cong₂ _+ₕ_ T.three-letter-product T.three-letter-product

  cube-on-finite-triples : CubeLaw (λ p → T.as-words (T.finite-word p))
  cube-on-finite-triples = subst CubeLaw (sym (funExt T.three-letters-agree)) cube-on-three

  stage-cube : CubeLaw T.as-words
  stage-cube = Iso.inv ST.PathIdTrunc₀Iso
    (PT.rec PT.squash₁ (λ p → Detect.Detect.homotopy (isConnectedKn 5)
      (λ v → cube (T.linear (T.as-words v))) (λ v → six (T.cubic (T.as-words v)))
      (λ a b c → funExt⁻ p (a , b , c))) (Iso.fun ST.PathIdTrunc₀Iso cube-on-finite-triples))

  conn = sphereConnected 2
  connected = isConnectedSubtr 2 1 conn
  module Read = R.J₂.LoopComparison 2 conn connected
  into-words : isConnectedFun 8 T.as-words
  into-words = isConnectedComp _ _ 8 (isEquiv→isConnected _ (snd Read.∞≃words) 8)
    (R.J₂.Stage.isConnectedInl 2 conn 3)

  words-cube : CubeLaw (λ x → x)
  words-cube = isoFunInjective (ST.setTruncIso (elim.isIsoPrecompose T.as-words 8
    (λ _ → coHomK 6 , Tr.isOfHLevelTrunc 8) into-words)) _ _ stage-cube

  loops-to-words = invEq (JL.J≃ΩΣ (S₊∙ 2) connected)

-- In integral cohomology the cube of the bottom James class is six
-- times the three-letter class. The equality is natural under every
-- map into the actual loop space, in particular on six-dimensional tests.
bottom-class : typ (Ω (S₊∙ 3)) → coHomK 2
bottom-class l = T.linear (loops-to-words l)

third-divided-power : typ (Ω (S₊∙ 3)) → coHomK 6
third-divided-power l = T.cubic (loops-to-words l)

cup-cube-is-six : {X : Type₀} (f : X → typ (Ω (S₊∙ 3))) →
  Path (coHom 6 X) ST.∣ (λ x → cube (bottom-class (f x))) ∣₂
    ST.∣ (λ x → six (third-divided-power (f x))) ∣₂
cup-cube-is-six f = cong (ST.map (λ h x → h (loops-to-words (f x)))) words-cube
