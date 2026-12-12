{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesHalfEta where

-- A map from the half-smash (S³ × S²)/S³ to ΩS³ splits pointwise
-- as its value on S² and a map through S³ ∧ S².  After restriction
-- along S⁶ the first term is constant and the second factors via η₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; lCancel; rCancel; assoc)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (toSuspPointed; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso; bot□)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SuspendedEtaChain using (η₅; η₅-choice)
import RelativeAxisSmash as Smash

L = Ω (S₊∙ 3)
T = typ L
module M = Smash.Axes (S₊∙ 3) (S₊∙ 2)
Half = P.cofib M.bottom

Bottom : Type₀
Bottom = (f : S₊∙ 6 →∙ S₊∙ 2) → ST.∣ suspMap 5 f ∣₂ ≡ 1π' 7

Factors : (S₊ 6 → T) → Type₀
Factors f = PT.∥ Σ[ h ∈ (S₊ 5 → T) ] h ∘ fst η₅ ≡ f ∥₁

can-point : {A : Pointed₀} → isConnected 2 (typ A) → (x : typ A) → PT.∥ x ≡ pt A ∥₁
can-point conn x = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1 conn x _))

loop-connected : isConnected 2 T
loop-connected = isConnectedPath 2 (isConnectedSubtr 3 1 (sphereConnected 3)) _ _

private
  unit = toSuspPointed (S₊∙ 2)

  through-unit : (a : S₊ 2 → T) → PT.∥ Σ[ d ∈ (S₊ 2 → S₊ 2) ] fst unit ∘ d ≡ a ∥₁
  through-unit a = PT.rec PT.squash₁ (λ p → PT.rec PT.squash₁ (λ { (u , q) → via p u q })
    (post-surjective 1 unit (isConnectedFunSubtr 3 1 _
      (isConnectedσ 1 {A = S₊∙ 2} (sphereConnected 2))) ST.∣ a , p ∣₂))
    (can-point {A = L} loop-connected (a (ptSn 2)))
    where
    via : (p : a (ptSn 2) ≡ pt L) (u : π' 2 (S₊∙ 2)) →
      fst (π'∘∙Hom 1 unit) u ≡ ST.∣ a , p ∣₂ →
      PT.∥ Σ[ d ∈ (S₊ 2 → S₊ 2) ] fst unit ∘ d ≡ a ∥₁
    via p = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ q → PT.squash₁ (f q) (g q)))
      λ f q → PT.map (λ r → fst f , cong fst r) (Iso.fun ST.PathIdTrunc₀Iso q)

  const-path : const∙ (S₊∙ 7) (S₊∙ 3) ≡ Iso.fun (botᵣIso {A = S₊∙ 2} 6) (const∙ _ _)
  fst (const-path i) north = north
  fst (const-path i) south = north
  fst (const-path i) (merid x j) = north
  snd (const-path i) = refl

  unit-zero : Bottom → (u : S₊∙ 6 →∙ S₊∙ 2) → PT.∥ fst unit ∘ fst u ≡ (λ _ → refl) ∥₁
  unit-zero small u = PT.map (λ p → cong fst
    (sym (Iso.ret adj (unit ∘∙ u)) ∙ cong (Iso.inv adj) (sym (bot□ 5 u) ∙ p ∙ const-path)
      ∙ Iso.ret adj (const∙ _ _)))
    (Iso.fun ST.PathIdTrunc₀Iso (small u))
    where adj = botᵣIso {A = S₊∙ 2} 6

  first : Bottom → (a : S₊ 2 → T) (u : S₊ 6 → S₊ 2) →
    PT.∥ a ∘ u ≡ (λ _ → refl) ∥₁
  first small a u = PT.rec PT.squash₁ (λ { (d , p) → PT.rec PT.squash₁
    (λ q → PT.map (λ r → cong (_∘ u) (sym p) ∙ r) (unit-zero small (d ∘ u , q)))
    (can-point {A = S₊∙ 2} (isConnectedSubtr 2 1 (sphereConnected 2)) (d (u (ptSn 6)))) })
    (through-unit a)

  coordinate : M.Double ≃ S₊ 5
  coordinate = compEquiv M.double≃smash (isoToEquiv (SphereSmashIso 3 2))

  fifth : (b : S₊ 5 → T) (u : S₊ 6 → S₊ 5) → Factors (b ∘ u)
  fifth b u = PT.rec PT.squash₁ (λ p → PT.map
    (λ { (inl q) → (λ _ → b (ptSn 5)) , cong (b ∘_) (cong fst (sym q))
       ; (inr q) → b , cong (b ∘_) (cong fst (sym q)) }) (η₅-choice (u , p)))
    (can-point {A = S₊∙ 5} (isConnectedSubtr 2 4 (sphereConnected 5)) (u (ptSn 6)))

  second : (b : M.Double → T) (u : S₊ 6 → M.Double) → Factors (b ∘ u)
  second b u = subst Factors (funExt λ x → cong b (retEq coordinate (u x)))
    (fifth (b ∘ invEq coordinate) (fst coordinate ∘ u))

  project : Half → S₊ 2
  project (P.inl tt) = ptSn 2
  project (P.inr xy) = snd xy
  project (P.push x i) = ptSn 2

  module Split (t : Half → T) where
    a = t ∘ M.vertical
    b : M.Double → T
    b (P.inl tt) = refl
    b (P.inr x) = sym (a (project x)) ∙ t x
    b (P.push y i) = lCancel (a y) (~ i)

    product : (x : Half) → a (project x) ∙ b (P.inr x) ≡ t x
    product x = assoc _ _ _ ∙ cong (_∙ t x) (rCancel _) ∙ sym (lUnit _)

half : Bottom → (t : Half → T) (u : S₊ 6 → Half) → Factors (t ∘ u)
half small t u = PT.rec PT.squash₁ (λ p → subst Factors
  (funExt λ x → lUnit _ ∙ cong (_∙ b (P.inr (u x))) (cong (λ z → z x) (sym p))
      ∙ product (u x)) (second b (P.inr ∘ u))) (first small a (project ∘ u))
  where open Split t
